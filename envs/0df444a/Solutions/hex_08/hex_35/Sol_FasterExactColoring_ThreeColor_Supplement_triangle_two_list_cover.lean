-- Prove2me | solution 1 for FasterExactColoring.ThreeColor.Supplement.triangle_two_list_cover
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-01T22:24:02.87228+00:00
-- url     : https://prove2.me/submissions/b838492b-d917-4d11-bb67-b2ea9bbab3ed

import Mathlib
import Definitions.hex_f9.hex_d1.Def_FasterExactColoring_ThreeColor_Supplement_TriangleLists

namespace TriangleRAM
inductive Op where
  | const (i v : ℕ) | add (i j k : ℕ) | sub (i j k : ℕ)
  | half (i j : ℕ) | load (i j : ℕ) | store (i j : ℕ)
end TriangleRAM

namespace TriangleRAM
inductive Cmd where
  | skip | op (p : Op) | seq (a b : Cmd)
  | branch (r : ℕ) (onZero onNonzero : Cmd)
  | whileNZ (r : ℕ) (body : Cmd)
end TriangleRAM

structure Treg2 (P0 P1 P2 P3 P4 : Prop) : Prop where
  next : P0
  dest : P1
  count : P2
  head : P3
  keep : P4


structure Treg3 (P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 : Prop) : Prop where
  table : P0
  tablePtr : P1
  width : P2
  candLower : P3
  candCount : P4
  candData : P5
  rowBase : P6
  rowCount : P7
  rowData : P8
  outBase : P9
  outBound : P10
  fuelValue : P11


namespace TriangleLocal
structure Env where
  h : ℕ
  pc : ℕ
  k : ℕ
  pc_le : pc ≤ h
  k_le : k ≤ h
  nine : 9^k ≤ h
  sixtyFour : 64^k ≤ h
end TriangleLocal

structure Treg5 (P0 P1 P2 P3 P4 P5 : Prop) : Prop where
  r66 : P0
  r67 : P1
  r69 : P2
  r70 : P3
  saved : P4
  frame : P5


structure Treg6 (P0 P1 P2 P3 P4 P5 : Prop) : Prop where
  r66 : P0
  r67 : P1
  r69 : P2
  r70 : P3
  out : P4
  frame : P5


structure Treg7 (P0 P1 P2 P3 : Prop) : Prop where
  ptr : P0
  remn : P1
  best : P2
  frame : P3


namespace TriangleCover.RoundDriver
structure Zone where
  k : ℕ
  rows : ℕ
  candidates : ℕ
end TriangleCover.RoundDriver

structure Treg9 (P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 P15 P16 P17 P18 : Prop) : Prop where
  bound : P0
  zero : P1
  tableReg : P2
  table : P3
  width : P4
  rb : P5
  count : P6
  cb : P7
  nc : P8
  outReg : P9
  fuelReg : P10
  cand : P11
  row : P12
  rlow : P13
  clow : P14
  rout : P15
  cout : P16
  sep : P17
  cap : P18


structure Treg10 (P0 P1 P2 : Prop) : Prop where
  ready : P0
  wrote : P1
  frame : P2


structure Treg11 (P0 P1 P2 P3 P4 : Prop) : Prop where
  bound : P0
  output : P1
  endPtr : P2
  stopped : P3
  frame : P4


structure Treg12 (P0 P1 P2 P3 P4 P5 P6 P7 : Prop) : Prop where
  firstBase : P0
  firstCount : P1
  firstWords : P2
  separate : P3
  secondCount : P4
  secondWords : P5
  free : P6
  high : P7


structure Treg13 (P0 P1 P2 P3 P4 P5 P6 : Prop) : Prop where
  pcok : P0
  kw : P1
  p9 : P2
  p16 : P3
  p18 : P4
  p64 : P5
  fuelok : P6


namespace TriangleEmit
structure R where
  left : ℕ := 0      
  right : ℕ := 0     
  baseR : ℕ := 0
  ptrL : ℕ := 0
  widthL : ℕ := 0
  src : ℕ := 0
  ptrR : ℕ := 0
  inner : ℕ := 0
  todo : ℕ := 0
  word : ℕ := 0
  dst : ℕ := 0
  widthR : ℕ := 0
end TriangleEmit

namespace TriangleEmit
inductive Field where | ptrL | widthL | left | baseR | widthR | right | dst
end TriangleEmit

namespace TriangleEmit
structure Layer where
  table : List (List ℕ)
  atAddr : ℕ
  width : ℕ
  dest : ℕ
end TriangleEmit

namespace TriangleEmit
structure Blob where
  width : ℕ
  rows : List (List ℕ)
end TriangleEmit

namespace TriangleIntegration
structure ShapeRec where
  width : ℕ
  count : ℕ
  atAddr : ℕ
  dest : ℕ
end TriangleIntegration

namespace TriangleMeta
inductive A where
  | add (i j k : Fin 16) | sub (i j k : Fin 16) | copy (i j : Fin 16) | lit (i : Fin 16) (v : ℕ) | push (i : Fin 16) | product (j : Fin 16)
end TriangleMeta

structure Treg20 (P0 P1 P2 P3 P4 P5 P6 : Prop) : Prop where
  bounded : P0
  zero : P1
  width : P2
  quot : P3
  rem : P4
  input : P5
  tables : P6


structure Treg21 (P0 P1 P2 P3 P4 P5 P6 P7 : Prop) : Prop where
  frame : P0
  fullWidth : P1
  fullCount : P2
  total : P3
  remWidth : P4
  remCount : P5
  remBlocks : P6
  one : P7


structure Treg22 (P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 P15 P16 P17 P18 P19 P20 : Prop) : Prop where
  bounded : P0
  zero : P1
  width : P2
  quot : P3
  rem : P4
  input : P5
  tables : P6
  strideReg : P7
  strideFormula : P8
  total : P9
  remBlocks : P10
  fullWidth : P11
  fullCount : P12
  remWidth : P13
  remCount : P14
  freeLt : P15
  strideOk : P16
  big : P17
  room : P18
  fullFits : P19
  remFits : P20



set_option autoImplicit false
open FasterExactColoring.ThreeColor.Supplement Finset
open scoped BigOperators

namespace TriangleCover

abbrev Pattern := Fin 3 → Fin 4
abbrev Seed := Fin 3 × Fin 3

def patterns : Finset Pattern := univ.filter (fun p : Pattern =>
  (∀ v w, p v = p w → v = w) ∧ ∃ v, p v = 3)

def hits (p : Pattern) : Finset Seed := univ.filter (fun s : Seed =>
  ∀ v, p v ∈ localChoice s.1 s.2 v)

private theorem patterns_card : patterns.card = 18 := by decide +kernel
private theorem hits_card : ∀ p ∈ patterns, (hits p).card = 2 := by decide +kernel
private theorem local_valid : ∀ (s : Seed) (v : Fin 3), (localChoice s.1 s.2 v).card = 2 := by
  have special : ∀ c : Fin 3, ((univ : Finset (Fin 4)).filter fun a => a.val < 3 ∧ a.val ≠ c.val).card = 2 := by intro c; fin_cases c <;> rfl
  rintro ⟨c,x⟩ v
  unfold localChoice
  split
  · exact special c
  · have hne : (⟨c.val, Nat.lt_trans c.isLt (by decide)⟩ : Fin 4) ≠ 3 := by
      intro e; have h := congrArg Fin.val e; change c.val = 3 at h; exact (Nat.ne_of_lt c.isLt) h
    simp [hne]

abbrev Config (n : ℕ) := Fin n → Pattern
abbrev Choice (n : ℕ) := Fin n → Seed

def configs (n : ℕ) : Finset (Config n) := Fintype.piFinset fun _ => patterns

def choices {n : ℕ} (p : Config n) : Finset (Choice n) := Fintype.piFinset fun i => hits (p i)

def assignment {n : ℕ} (s : Choice n) : TwoLists n := fun v => localChoice (s v.1).1 (s v.1).2 v.2

private theorem count_configs (n : ℕ) : (configs n).card = 18^n := by
  simp [configs, patterns_card]

private theorem count_choices {n : ℕ} {p : Config n} (hp : p ∈ configs n) : (choices p).card = 2^n := by
  have h i := hits_card (p i) (Fintype.mem_piFinset.mp hp i)
  simp [choices, h]

private theorem enough_steps (n k : ℕ) (hk : (9/2 : ℝ)^n * n * Real.log 18 < k) :
    (18:ℝ)^n * (1-(2/9:ℝ)^n)^k < 1 := by
  let q := (2/9 : ℝ)^n
  have hq : 0 < q := by dsimp [q]; positivity
  have hq' : q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hprod : q * (9/2 : ℝ)^n = 1 := by simp [q, ← mul_pow]
  have hexp : (18 : ℝ)^n * Real.exp (-q)^k < 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_log (by norm_num : (0:ℝ) < 18), ← Real.exp_nat_mul,
      ← Real.exp_add, Real.exp_lt_one_iff]
    have hh := mul_lt_mul_of_pos_left hk hq
    rw [← mul_assoc, ← mul_assoc, hprod, one_mul] at hh
    linarith only [hh]
  exact lt_of_le_of_lt (by
    gcongr
    linarith only [Real.add_one_le_exp (-q)]) hexp

open Filter


theorem envelope_sublinear : sublinear coverEnvelope := by
  have hL := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 18)
  have h18 : Real.log 18 ≤ 17 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 18)]
  have hm1 (n : ℕ) : 1 ≤ coverBlockSize n := le_max_left _ _
  constructor
  · intro n
    unfold coverEnvelope
    split
    · exact le_rfl
    · exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hL)))
  intro ε hε
  have hmTop : Tendsto (fun n => (coverBlockSize n : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono (f := fun n : ℕ => Real.log ((n+2:ℕ):ℝ))
    · intro n
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    · apply Real.tendsto_log_atTop.comp
      exact tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) (fun n => by push_cast; exact le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
  have htop : Tendsto (fun n => (18:ℝ)*coverBlockSize n) atTop atTop := by
    apply tendsto_atTop_mono (f := fun n : ℕ => (coverBlockSize n:ℝ)) _ hmTop
    intro n; exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num)
  have hsmall := htop.eventually (Real.isLittleO_log_id_atTop.bound (show 0 < ε/54 by positivity))
  apply eventually_atTop.mp
  filter_upwards [hsmall, eventually_ge_atTop 1] with n h hn
  let m := coverBlockSize n
  let b := coverBlockCount n
  have hm : (1:ℝ) ≤ m := by exact_mod_cast hm1 n
  have hml : m ≤ n+1 := by
    refine max_le (by omega) (Nat.ceil_le.mpr ?_)
    push_cast
    linarith only [Real.log_le_sub_one_of_pos (show 0 < (n:ℝ)+2 by positivity)]
  have hbm : b*m ≤ 3*n := calc
    _ ≤ n+m-1 := Nat.div_mul_le_self _ _
    _ ≤ _ := by omega
  have hbm' : (b:ℝ)*m ≤ 3*n := by exact_mod_cast hbm
  have h18m : (0:ℝ) < 18*m := by positivity
  have hlog : 0 ≤ Real.log (18*m) := Real.log_nonneg (by linarith only [hm])
  change ‖Real.log ((18:ℝ)*m)‖ ≤ ε/54 * ‖id ((18:ℝ)*m)‖ at h
  simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg hlog, abs_of_nonneg h18m.le] at h
  have hmarg : 0 < (m:ℝ)*Real.log 18+1 := by positivity
  have harg : (m:ℝ)*Real.log 18+1 ≤ 18*m := by linarith only [mul_nonneg (sub_nonneg.mpr h18) (Nat.cast_nonneg m : 0 ≤ (m:ℝ)), hm]
  have hlog' := Real.log_le_log hmarg harg
  have hlo : Real.log ((m:ℝ)*Real.log 18+1) ≤ (ε/3)*m := by linarith only [hlog',h]
  rw [coverEnvelope, if_neg (show n ≠ 0 by omega)]
  change (b:ℝ) * _ ≤ _
  calc
    _ ≤ (b:ℝ) * ((ε/3)*m) := mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg _)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hbm' hε.le]


def allChoices : (n : ℕ) → List (Choice n)
  | 0 => [Fin.elim0]
  | n+1 => (List.finRange 3).flatMap fun c => (List.finRange 3).flatMap fun x =>
      (allChoices n).map fun s => Fin.cons (c,x) s

private theorem mem_all {n : ℕ} (s : Choice n) : s ∈ allChoices n := by
  induction n with
  | zero => simp [allChoices, Subsingleton.elim s (Fin.elim0 : Choice 0)]
  | succ n ih =>
    simp only [allChoices, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
    exact ⟨(s 0).1, (s 0).2, Fin.tail s, ih _, Fin.cons_self_tail s⟩

def score {n : ℕ} (U : Finset (Config n)) (s : Choice n) : ℕ :=
  (U.filter (fun p => s ∈ choices p)).card

def best {n : ℕ} (U : Finset (Config n)) : Choice n :=
  ((allChoices n).argmax (score U)).getD (fun _ => (0,0))

private theorem best_le {n : ℕ} (U : Finset (Config n)) (s : Choice n) : score U s ≤ score U (best U) := by
  have hmem := mem_all s
  cases h : (allChoices n).argmax (score U) with
  | none => simp_all
  | some a => simpa [best,h] using List.le_of_mem_argmax (f := score U) hmem (show a ∈ (allChoices n).argmax (score U) by simp [h])

def misses {n : ℕ} (U : Finset (Config n)) (s : Choice n) : Finset (Config n) :=
  U.filter fun p => s ∉ choices p

private theorem score_sum {n : ℕ} {U : Finset (Config n)} (hU : U ⊆ configs n) :
    (∑ s : Choice n, score U s) = U.card * 2^n := by
  calc
    _ = ∑ s : Choice n, ∑ p ∈ U, if s ∈ choices p then 1 else 0 := by simp only [score, Finset.card_filter]
    _ = ∑ p ∈ U, ∑ s : Choice n, if s ∈ choices p then 1 else 0 := sum_comm
    _ = ∑ p ∈ U, (choices p).card := by simp
    _ = ∑ _p ∈ U, 2^n := sum_congr rfl (fun p hp => count_choices (hU hp))
    _ = _ := by simp

private theorem best_contracts {n : ℕ} {U : Finset (Config n)} (hU : U ⊆ configs n) :
    ((misses U (best U)).card : ℝ) ≤ U.card * (1-(2/9:ℝ)^n) := by
  have hsum := calc
    U.card * 2^n = ∑ s : Choice n, score U s := (score_sum hU).symm
    _ ≤ ∑ _s : Choice n, score U (best U) := sum_le_sum (fun s _ => best_le U s)
    _ = 9^n * score U (best U) := by simp
  have hu : (misses U (best U)).card + score U (best U) = U.card := by
    simpa only [misses, score, add_comm] using (card_filter_add_card_filter_not (s := U) (p := fun p => best U ∈ choices p))
  have hb : (U.card:ℝ)*2^n ≤ 9^n*(score U (best U):ℝ) := by exact_mod_cast hsum
  have hu' : ((misses U (best U)).card:ℝ) + score U (best U) = U.card := by exact_mod_cast hu
  have pos9 : 0 < (9:ℝ)^n := pow_pos (by norm_num) _
  rw [mul_sub,mul_one,div_pow,mul_div_assoc']
  exact le_sub_iff_add_le.mpr (hu'.le.trans' (add_le_add_right ((div_le_iff₀ pos9).mpr (by simpa only [mul_comm] using hb)) _))


def greedy {n : ℕ} (U : Finset (Config n)) : ℕ → List (Choice n)
  | 0 => []
  | k+1 => if U = ∅ then [] else
      let a := best U
      a :: greedy (misses U a) k

private theorem greedy_spec {n : ℕ} (k : ℕ) (U : Finset (Config n)) (hU : U ⊆ configs n)
    (fuel : ℕ) (hk : k ≤ fuel) (hsmall : (U.card:ℝ)*(1-(2/9:ℝ)^n)^k < 1) :
    (greedy U fuel).length ≤ k ∧ ∀ p ∈ U, ∃ s ∈ greedy U fuel, s ∈ choices p := by
  have empty (f : ℕ) : greedy (n := n) ∅ f = [] := by cases f <;> simp [greedy]
  induction k generalizing U fuel with
  | zero =>
    have hzero : U = ∅ := by
      have hu : (U.card:ℝ) < 1 := by simpa using hsmall
      have hu' : U.card < 1 := by exact_mod_cast hu
      exact card_eq_zero.mp (by omega)
    simp [hzero,empty]
  | succ k ih =>
    by_cases hn : U = ∅
    · simp [hn,empty]
    obtain ⟨f,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show fuel ≠ 0 by omega)
    let a := best U
    have hsub : misses U a ⊆ U := filter_subset _ _
    have hc := best_contracts hU
    have hx : 0 ≤ 1-(2/9:ℝ)^n := sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
    have hrem : ((misses U a).card:ℝ)*(1-(2/9:ℝ)^n)^k < 1 := by
      refine (mul_le_mul_of_nonneg_right hc (pow_nonneg hx k)).trans_lt ?_
      rw [pow_succ] at hsmall
      simpa only [mul_assoc, mul_left_comm, mul_comm] using hsmall
    obtain ⟨hsize,hcov⟩ := ih _ (hsub.trans hU) f (by omega) hrem
    simp only [greedy, if_neg hn, List.length_cons, Nat.succ_le_succ_iff, List.mem_cons]
    refine ⟨hsize, fun p hp => ?_⟩
    by_cases ha : a ∈ choices p
    · exact ⟨a, Or.inl rfl, ha⟩
    · obtain ⟨s,hs,hs'⟩ := hcov p (mem_filter.mpr ⟨hp,ha⟩)
      exact ⟨s,Or.inr hs,hs'⟩


def blockFamily (n : ℕ) : List (TwoLists n) :=
  ((greedy (configs n) (9^n * (18*n) + 1)).map assignment).dedup

theorem blockFamily_spec (n : ℕ) :
    (blockFamily n).Nodup ∧ (∀ L ∈ blockFamily n, twoListsValid L) ∧
    (∀ f : TriangleVertex n → Fin 4, triangleColoring f → ∃ L ∈ blockFamily n, compatible f L) ∧
    ((blockFamily n).length : ℝ) ≤ (9/2 : ℝ)^n * ((n:ℝ) * Real.log 18 + 1) := by
  let D := (9/2 : ℝ)^n
  let K := D * n * Real.log 18
  let k : ℕ := ⌊K⌋₊ + 1
  let fuel := 9^n * (18*n) + 1
  have hlt : K < k := by simpa [k] using Nat.lt_floor_add_one K
  have hD : 1 ≤ D := one_le_pow₀ (by norm_num)
  have hL := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 18)
  have hL' : Real.log 18 ≤ 18 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 18)]
  have hK : 0 ≤ K := by dsimp [K,D]; positivity
  have hk : k ≤ fuel := by
    apply Nat.succ_le_succ
    apply Nat.floor_le_of_le
    push_cast
    calc
      _ ≤ (9:ℝ)^n * n * 18 := by dsimp [K,D]; gcongr; norm_num
      _ = _ := by ring
  have hs : ((configs n).card:ℝ) * (1-(2/9:ℝ)^n)^k < 1 := by
    simpa [count_configs] using enough_steps n k hlt
  obtain ⟨hlen,hcov⟩ := greedy_spec k (configs n) (fun _ h => h) fuel hk hs
  refine ⟨List.nodup_dedup _, ?_, ?_, ?_⟩
  · intro L h
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp h)
    exact fun v => local_valid _ _
  · intro f hf
    let p : Config n := fun i v => f (i,v)
    have hp : p ∈ configs n := Fintype.mem_piFinset.mpr fun i => mem_filter.mpr ⟨mem_univ _, hf i⟩
    obtain ⟨s, hs, hsp⟩ := hcov p hp
    refine ⟨assignment s, List.mem_dedup.mpr (List.mem_map.mpr ⟨s,hs,rfl⟩), fun v => ?_⟩
    exact (mem_filter.mp (Fintype.mem_piFinset.mp hsp v.1)).2 v.2
  · have hlen' : (blockFamily n).length ≤ k := calc
      _ ≤ ((greedy (configs n) fuel).map assignment).length := (List.dedup_sublist _).length_le
      _ ≤ _ := by simpa using hlen
    calc
      ((blockFamily n).length : ℝ) ≤ k := by exact_mod_cast hlen'
      _ ≤ K+1 := by simp only [k, Nat.cast_add, Nat.cast_one]; linarith [Nat.floor_le hK]
      _ ≤ _ := by simpa only [K,D,mul_add,mul_one,mul_assoc] using add_le_add_right hD K

def joinPair {a b : ℕ} (P : TwoLists a × TwoLists b) : TwoLists (a+b) := fun (i,v) =>
  Fin.addCases (fun x => P.1 (x,v)) (fun x => P.2 (x,v)) i

private theorem join_inj {a b : ℕ} : Function.Injective (@joinPair a b) := by
  intro P Q heq
  apply Prod.ext
  · funext ⟨i,v⟩
    simpa [joinPair] using congrFun heq (Fin.castAdd b i,v)
  · funext ⟨i,v⟩
    simpa [joinPair] using congrFun heq (Fin.natAdd a i,v)

def assembled : (bs : List ℕ) → List (TwoLists bs.sum)
  | [] => [fun v => Fin.elim0 v.1]
  | j::bs => ((blockFamily j).product (assembled bs)).map joinPair

def covers {n : ℕ} (F : List (TwoLists n)) : Prop :=
  F.Nodup ∧ (∀ L ∈ F, twoListsValid L) ∧
  (∀ f : TriangleVertex n → Fin 4, triangleColoring f → ∃ L ∈ F, compatible f L)

private theorem joined_covers {j b : ℕ} (A : List (TwoLists j)) (B : List (TwoLists b)) (ha : covers A) (hb : covers B) : covers ((A.product B).map joinPair) := by
  obtain ⟨hn1,hv1,hc1⟩ := ha
  obtain ⟨hn2,hv2,hc2⟩ := hb
  refine ⟨(hn1.product hn2).map join_inj, ?_, ?_⟩
  · intro L hL
    obtain ⟨⟨L1,L2⟩,hP,rfl⟩ := List.mem_map.mp hL
    obtain ⟨h1,h2⟩ := List.mem_product.mp hP
    intro ⟨i,v⟩
    induction i using Fin.addCases with
    | left k => simpa [joinPair] using hv1 L1 h1 (k,v)
    | right k => simpa [joinPair] using hv2 L2 h2 (k,v)
  · intro f hf
    let f1 : TriangleVertex j → Fin 4 := fun (k,v) => f (Fin.castAdd b k,v)
    let f2 : TriangleVertex b → Fin 4 := fun (k,v) => f (Fin.natAdd j k,v)
    obtain ⟨L1,h1,hL1⟩ := hc1 f1 (fun k => hf (Fin.castAdd b k))
    obtain ⟨L2,h2,hL2⟩ := hc2 f2 (fun k => hf (Fin.natAdd j k))
    refine ⟨joinPair (L1,L2), List.mem_map.mpr ⟨(L1,L2), List.mem_product.mpr ⟨h1,h2⟩,rfl⟩,?_⟩
    intro ⟨i,v⟩
    induction i using Fin.addCases with
    | left k => simpa [joinPair, f1] using hL1 (k,v)
    | right k => simpa [joinPair, f2] using hL2 (k,v)

theorem assembled_covers (bs : List ℕ) : covers (assembled bs) := by
  induction bs with
  | nil =>
    refine ⟨by simp [assembled], ?_, ?_⟩
    · intro L _ v; exact Fin.elim0 v.1
    · intro f _; exact ⟨_, List.mem_cons_self, fun v => Fin.elim0 v.1⟩
  | cons j bs ih =>
    obtain ⟨hn1,hv1,hc1,_⟩ := blockFamily_spec j
    exact joined_covers _ _ ⟨hn1,hv1,hc1⟩ ih


def assemblySize (bs : List ℕ) : ℕ := (bs.map (fun j => (blockFamily j).length)).prod

private theorem assembled_length (bs : List ℕ) : (assembled bs).length = assemblySize bs := by
  induction bs with
  | nil => simp [assembled,assemblySize]
  | cons j bs ih =>
    change (List.map (@joinPair j bs.sum) _).length = (blockFamily j).length * assemblySize bs
    rw [List.length_map, ← ih]
    exact List.length_product _ _

def blocks (n m : ℕ) : List ℕ := if n = 0 then [] else
  List.replicate ((n-1)/m) m ++ [(n-1)%m+1]

private theorem blocks_sum (n m : ℕ) : (blocks n m).sum = n := by
  by_cases hn : n = 0
  · simp [blocks,hn]
  simp [blocks,hn,List.sum_replicate]
  have h := Nat.div_add_mod (n-1) m
  rw [Nat.mul_comm] at h
  omega

private theorem blocks_max (n m : ℕ) (hm : 0 < m) : ∀ j ∈ blocks n m, j ≤ m := by
  by_cases hn : n = 0
  · simp [blocks,hn]
  intro j hj
  simp [blocks,hn] at hj
  rcases hj with ⟨_,rfl⟩ | rfl
  · rfl
  · exact Nat.mod_lt _ hm

private theorem blocks_length (n m : ℕ) (hm : 0 < m) (hn : n ≠ 0) :
    (blocks n m).length = (n+m-1)/m := by
  simp [blocks,hn]
  rw [show n+m-1 = (n-1)+m by omega, Nat.add_div_right _ hm]

private theorem size_covers_log (n : ℕ) : coverBlockSize n ≤ (n+2).size := by
  have hn := Nat.lt_size_self (n+2)
  refine max_le ?_ (Nat.ceil_le.mpr ?_)
  · by_contra! h
    have : (n+2).size = 0 := by omega
    simp [this] at hn
  · have hpow : ((n+2 : ℕ):ℝ) ≤ (2:ℝ)^(n+2).size := by exact_mod_cast hn.le
    calc
      _ ≤ Real.log ((2:ℝ)^(n+2).size) := Real.log_le_log (by positivity) hpow
      _ ≤ _ := by
        rw [Real.log_pow]
        nlinarith [mul_nonneg (Nat.cast_nonneg ((n+2).size) : 0 ≤ ((n+2).size:ℝ)) (sub_nonneg.mpr (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)))]


def widths (n : ℕ) : List ℕ := (List.range (n+2).size).map Nat.succ

private theorem family_aux {n : ℕ} {bs : List ℕ} (h : bs.sum = n) :
    covers (h ▸ assembled bs) ∧ ((h ▸ assembled bs : List (TwoLists n))).length = assemblySize bs := by
  cases h
  exact ⟨assembled_covers bs,assembled_length bs⟩

private theorem flat_length {α β : Type*} (xs : List α) (g : α → List β) (t : ℕ)
    (h : ∀ x ∈ xs, (g x).length = t) : (xs.flatMap g).length = xs.length*t := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    rw [h _ List.mem_cons_self,ih (fun y hy => h _ (List.mem_cons_of_mem _ hy)),Nat.add_comm]

private theorem listCode_length {n : ℕ} {L : TwoLists n} (hv : twoListsValid L) :
    (twoListsCode L).length = 9*n := by
  unfold twoListsCode
  rw [flat_length _ _ 9]
  · simp [Nat.mul_comm]
  · intro i _
    rw [flat_length _ _ 3]
    · simp
    · intro v _; simp [twoListsCode.vertexList,hv (i,v)]

private theorem familyCode_length {n : ℕ} {F : List (TwoLists n)} (hv : ∀ L ∈ F, twoListsValid L) :
    (triangleFamilyCode F).length = 1+9*n*F.length := by
  unfold triangleFamilyCode
  simp only [List.length_cons,flat_length _ _ (9*n) (fun L hL => listCode_length (hv L hL))]
  ring

private theorem familyCode_word {n : ℕ} {F : List (TwoLists n)} (hv : ∀ L ∈ F, twoListsValid L)
    {x : ℕ} (hx : x ∈ triangleFamilyCode F) : x = F.length ∨ x ≤ 3 := by
  obtain he | hx := List.mem_cons.mp hx
  · exact Or.inl he
  right
  obtain ⟨L,hL,hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨i,_,hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨v,_,hx⟩ := List.mem_flatMap.mp hx
  obtain he|hx := List.mem_cons.mp hx
  · rw [he,hv L hL (i,v)]; decide
  · obtain ⟨c,_,rfl⟩ := List.mem_map.mp hx
    have := c.isLt; omega


theorem output_charge {n : ℕ} {F : List (TwoLists n)} (hn : F.Nodup) (hv : ∀ L ∈ F, twoListsValid L)
    (c : MinrankTW.Config) (hy : FasterExactColoring.ThreeColor.output c = triangleFamilyCode F) :
    FasterExactColoring.ThreeColor.outputCost c ≤ 1000 * (n+1)^2 * (F.length+1) := by
  have hlen : c.mem 1 = 1+9*n*F.length := by
    simpa [FasterExactColoring.ThreeColor.output, familyCode_length hv] using congrArg List.length hy
  have hcard : F.length ≤ 2^(12*n) := by
    refine hn.length_le_card.trans_eq ?_
    calc
      _ = 16^(n*3) := by simp [TwoLists,TriangleVertex]
      _ = (2^4)^(n*3) := rfl
      _ = _ := by rw [← pow_mul]; congr 1; ring
  let D := 13*n+7
  have hbound : 16 + c.mem 1 < 2^D := by
    have hh : n*F.length ≤ 2^n * 2^(12*n) := Nat.mul_le_mul n.lt_two_pow_self.le hcard
    have hpos : 0 < 2^n * 2^(12*n) := by positivity
    rw [hlen, show D = (n + 12*n)+7 by dsimp [D]; omega,pow_add,pow_add]
    norm_num; nlinarith only [hh,hpos]
  have hsize : MinrankTW.logLen (c.mem 1) ≤ D+1 := Nat.succ_le_succ (Nat.size_le.mpr (by omega))
  have hword (i : ℕ) (hi : i < c.mem 1) : MinrankTW.logLen (c.mem (16+i)) ≤ D+1 := by
    have hmem : c.mem (16+i) ∈ triangleFamilyCode F := hy ▸ List.mem_map_of_mem (f := fun i => c.mem (16+i)) (List.mem_range.mpr hi)
    obtain h | h := familyCode_word hv hmem
    · refine Nat.succ_le_succ (Nat.size_le.mpr ?_)
      rw [h]
      exact hcard.trans_lt (Nat.pow_lt_pow_right (by decide) (show 12*n < D by dsimp [D];omega))
    · refine Nat.succ_le_succ (Nat.size_le.mpr ?_)
      have hd : 4 ≤ 2^D := Nat.pow_le_pow_right (n := 2) (by decide) (show 2 ≤ D by dsimp [D];omega)
      omega
  have haddr (i : ℕ) (hi : i < c.mem 1) : MinrankTW.logLen (16+i) ≤ D+1 := Nat.succ_le_succ (Nat.size_le.mpr (by omega))
  unfold FasterExactColoring.ThreeColor.outputCost
  have hsum := List.sum_le_card_nsmul ((List.range (c.mem 1)).map (fun i => 1 + MinrankTW.logLen (16+i) + MinrankTW.logLen (c.mem (16+i)))) (2*D+3) (by
    intro _ h; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    have hi' := List.mem_range.mp hi; have := hword i hi'; have := haddr i hi'; omega)
  simp only [List.length_map, List.length_range, nsmul_eq_mul] at hsum
  apply (Nat.add_le_add hsize hsum).trans
  rw [hlen]
  dsimp [D]
  ring_nf
  omega

end TriangleCover


namespace TriangleCover

private theorem assembly_factors (bs : List ℕ) :
    (assemblySize bs : ℝ) ≤ (9/2:ℝ)^bs.sum *
      (bs.map fun j : ℕ => (1:ℝ) + Real.log 18 * j).prod := by
  induction bs with
  | nil => simp [assemblySize]
  | cons j bs ih =>
    have h := (blockFamily_spec j).2.2.2
    change (((blockFamily j).length * assemblySize bs : ℕ) : ℝ) ≤ _
    push_cast
    simp only [List.sum_cons, List.map_cons, List.prod_cons, pow_add]
    calc
      _ ≤ ((9/2:ℝ)^j * ((j:ℝ) * Real.log 18 + 1)) *
          ((9/2:ℝ)^bs.sum * (bs.map fun j : ℕ => (1:ℝ)+Real.log 18*j).prod) := by gcongr
      _ = _ := by ring

private theorem factor_tangent (a : ℝ) (ha : 0 ≤ a) (m : ℕ) (bs : List ℕ) :
    (bs.map (fun j : ℕ => 1 + a*j)).prod ≤ (1 + a*m)^bs.length *
      Real.exp (a*((bs.sum:ℝ) - m*bs.length)/(1 + a*m)) := by
  let K : ℝ := 1 + a*m
  have hK : 0 < K := by dsimp [K]; positivity
  induction bs with
  | nil => simp
  | cons j bs ih =>
    have hsingle : 1 + a*j ≤ K * Real.exp (a*((j:ℝ)-m)/K) := by
      have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a*((j:ℝ)-m)/K)) hK.le
      apply le_trans _ h
      apply le_of_eq
      field_simp [hK.ne']
      dsimp [K]
      ring
    simp only [List.map_cons, List.prod_cons, List.length_cons, List.sum_cons, Nat.cast_add,
      Nat.cast_one, Nat.cast_succ, pow_succ]
    calc
      _ ≤ (K * Real.exp (a*((j:ℝ)-m)/K)) *
          ((1+a*m)^bs.length * Real.exp (a*((bs.sum:ℝ) - m*bs.length)/K)) := by
        gcongr
        exact List.prod_nonneg (by simp only [List.mem_map]; rintro x ⟨k,_,rfl⟩; positivity)
      _ = _ := by
        simp only [K]
        rw [show ∀ (u v w z:ℝ), (u*v)*(w*z) = w*u*(v*z) by intros; ring, ← Real.exp_add]
        congr 2 <;> ring



theorem assembly_bound_avg (bs : List ℕ) {m b : ℕ} (hb : bs.length ≤ b) (hn : bs.sum ≤ m*b) :
    (assemblySize bs : ℝ) ≤ (9/2:ℝ)^bs.sum * (1+Real.log 18*m)^b := by
  let pad := bs ++ List.replicate (b-bs.length) 0
  have hl : pad.length = b := by simp [pad]; omega
  have hs : pad.sum = bs.sum := by simp [pad]
  have hp : (pad.map fun j : ℕ => (1:ℝ)+Real.log 18*j).prod =
      (bs.map fun j : ℕ => (1:ℝ)+Real.log 18*j).prod := by simp [pad]
  have ha := Real.log_nonneg (show (1:ℝ) ≤ 18 by norm_num)
  have h := factor_tangent _ ha m pad
  rw [hl,hs,hp] at h
  have hk : 0 < 1+Real.log 18*(m:ℝ) := by positivity
  have hsub : (bs.sum:ℝ) ≤ m*b := by exact_mod_cast hn
  have he := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos ha (sub_nonpos.mpr hsub)) hk.le)
  apply (assembly_factors bs).trans
  gcongr
  exact h.trans (by simpa using mul_le_mul_of_nonneg_left he (pow_nonneg hk.le b))


def fixedWidthFamily (n : ℕ) : List (TwoLists n) :=
  (blocks_sum n (n+2).size) ▸ assembled (blocks n (n+2).size)

theorem fixedWidthFamily_spec (n : ℕ) : covers (fixedWidthFamily n) ∧
    ((fixedWidthFamily n).length : ℝ) ≤ (9/2:ℝ)^n * Real.exp (coverEnvelope n) := by
  let w := (n+2).size
  let m := coverBlockSize n
  have hm : 0 < m := Nat.zero_lt_one.trans_le (le_max_left _ _)
  have hmw : m ≤ w := size_covers_log n
  have hw := lt_of_lt_of_le hm hmw
  obtain ⟨hc,hlen⟩ := family_aux (blocks_sum n w)
  refine ⟨hc, ?_⟩
  change ((((blocks_sum n w) ▸ assembled (blocks n w) : List (TwoLists n))).length : ℝ) ≤ _
  rw [hlen]
  by_cases hn : n = 0
  · simp [hn,blocks,assemblySize,coverEnvelope]
  let b := (blocks n m).length
  have hcount : (blocks n w).length ≤ b := by
    simp [blocks,hn,b]
    exact Nat.div_le_div_left hmw hm
  have hnm : n ≤ m*b := by
    rw [← blocks_sum n m]
    apply List.sum_le_card_nsmul _ _ (blocks_max n m hm) |>.trans
    simp [b,mul_comm]
  calc
    _ ≤ (9/2:ℝ)^(blocks n w).sum * (1+Real.log 18*m)^b :=
      assembly_bound_avg _ hcount (by simpa [blocks_sum] using hnm)
    _ = _ := by
      rw [blocks_sum, coverEnvelope,if_neg hn,Real.exp_nat_mul,Real.exp_log (by positivity)]
      dsimp [b]
      rw [blocks_length _ _ hm hn]
      simp [coverBlockCount, m, mul_comm, add_comm]
end TriangleCover

namespace TriangleCover.Words


def colorAt (x : ℕ) (i : Fin 3) : Fin 4 := ⟨(x / 4^i.val)%4,Nat.mod_lt _ (by decide)⟩
def colorCode (p : Pattern) : ℕ := (p 0).val + 4*(p 1).val + 16*(p 2).val
def seedAt (x : ℕ) : Seed := (⟨(x/3)%3,Nat.mod_lt _ (by decide)⟩,⟨x%3,Nat.mod_lt _ (by decide)⟩)
def seedCode (s : Seed) : ℕ := 3*s.1.val + s.2.val

private theorem digit_lemmas : (∀ p : Pattern, colorAt (colorCode p) = p ∧ colorCode p < 64) ∧
    (∀ i : Fin 64, colorCode (colorAt i) = i.val) ∧
    (∀ s : Seed, seedAt (seedCode s) = s ∧ seedCode s < 16) := by
  constructor
  · intro p
    have a := (p 0).isLt; have b := (p 1).isLt; have c := (p 2).isLt
    constructor
    · funext i; apply Fin.ext; fin_cases i <;> change (_ / _ % 4) = _ <;>
        simp only [colorCode, Fin.val_zero, Fin.val_one, Fin.reduceFinMk, pow_zero, pow_one] <;> omega
    · unfold colorCode; omega
  · constructor
    · intro i
      have hi := i.isLt
      change i.val / 1 % 4 + 4 * (i.val / 4 % 4) + 16 * (i.val / 16 % 4) = i.val
      omega
    · rintro ⟨a,b⟩
      have ha := a.isLt; have hb := b.isLt
      constructor
      · apply Prod.ext <;> apply Fin.ext
        · change ((3*a.val+b.val)/3)%3=a.val; omega
        · change (3*a.val+b.val)%3=b.val; omega
      · change 3*a.val+b.val < 16; omega

def unpack {α : Type} (b : ℕ) (readDigit : ℕ → α) : (k : ℕ) → ℕ → Fin k → α
  | 0, _ => Fin.elim0
  | k+1, x => Fin.cons (readDigit (x%b)) (unpack b readDigit k (x/b))

def pack {α : Type} (b : ℕ) (writeDigit : α → ℕ) : {k : ℕ} → (Fin k → α) → ℕ
  | 0, _ => 0
  | _+1, v => writeDigit (v 0) + b*pack b writeDigit (Fin.tail v)

private theorem unpack_pack {α : Type} {b : ℕ} (hb : 0 < b) (r : ℕ → α) (w : α → ℕ)
    (hr : ∀ a, r (w a) = a ∧ w a < b) {k : ℕ} (v : Fin k → α) :
    unpack b r k (pack b w v) = v ∧ pack b w v < b^k := by
  induction k with
  | zero => exact ⟨Subsingleton.elim _ _,by simp [pack]⟩
  | succ k ih =>
    obtain ⟨he,hl⟩ := ih (Fin.tail v)
    obtain ⟨hd,hb'⟩ := hr (v 0)
    constructor
    · simp [pack,unpack,Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hb', Nat.mod_eq_of_lt hb',hd,he]
    · rw [pack,pow_succ']
      have := Nat.mul_le_mul_left b (Nat.succ_le_of_lt hl)
      rw [Nat.mul_succ] at this
      omega

private theorem pack_unpacked {k x : ℕ} (h : x < 64^k) :
    pack 64 colorCode (unpack 64 colorAt k x) = x := by
  induction k generalizing x with
  | zero => simp only [pow_zero] at h; simp [pack]; omega
  | succ k ih =>
    have hq : x/64 < 64^k := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [pow_succ] using h)
    simp only [pack,unpack,Fin.cons_zero,Fin.tail_cons,ih hq]
    rw [show colorCode (colorAt (x%64)) = x%64 from digit_lemmas.2.1 ⟨x%64,Nat.mod_lt _ (by decide)⟩]
    omega

abbrev row (k x : ℕ) : Config k := unpack 64 colorAt k x
abbrev seed (k x : ℕ) : Choice k := unpack 16 seedAt k x

def validDigit (p : ℕ) : Bool :=
  let z := colorAt p
  decide ((∀ v w, z v = z w → v = w) ∧ ∃ v, z v = 3)

def localHit (p s : ℕ) : Bool :=
  decide (∀ v, colorAt p v ∈ localChoice (seedAt s).1 (seedAt s).2 v)

private theorem local_tables : (∀ p : Fin 64, validDigit p = true ↔ colorAt p ∈ patterns) ∧
    (∀ (p : Fin 64) (s : Fin 16), localHit p s = true ↔ seedAt s ∈ hits (colorAt p)) := by
  constructor <;> intros <;> simp only [validDigit,localHit,decide_eq_true_eq,patterns,hits,
    Finset.mem_filter,Finset.mem_univ,true_and]

def validWord : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, p => validDigit (p%64) && validWord k (p/64)

def wordHit : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, p, s => localHit (p%64) (s%16) && wordHit k (p/64) (s/16)

private theorem valid_iff (k p : ℕ) : validWord k p = true ↔ row k p ∈ configs k := by
  induction k generalizing p with
  | zero => simp [validWord,configs]; exact Subsingleton.elim _ _
  | succ k ih =>
    simp only [validWord,Bool.and_eq_true,ih,configs,Fintype.mem_piFinset]
    rw [(local_tables.1 ⟨p%64,Nat.mod_lt _ (by decide)⟩)]
    simp [row,unpack,Fin.forall_fin_succ]

private theorem wordHit_iff (k p s : ℕ) : wordHit k p s = true ↔ seed k s ∈ choices (row k p) := by
  induction k generalizing p s with
  | zero => simp [wordHit,choices]; exact Subsingleton.elim _ _
  | succ k ih =>
    simp only [wordHit,Bool.and_eq_true,ih,choices,Fintype.mem_piFinset]
    rw [(local_tables.2 ⟨p%64,Nat.mod_lt _ (by decide)⟩ ⟨s%16,Nat.mod_lt _ (by decide)⟩)]
    simp [row,seed,unpack,Fin.forall_fin_succ]


def seedDigits : List ℕ := [0,1,2,3,4,5,6,7,8]

def candidateWords : ℕ → List ℕ
  | 0 => [0]
  | k+1 => seedDigits.flatMap fun a => (candidateWords k).map fun z => a + 16*z

private theorem candidateWords_eq (k : ℕ) : (candidateWords k).map (seed k) = allChoices k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hd : seedDigits = (List.finRange 3).flatMap (fun c => (List.finRange 3).map (fun x => seedCode (c,x))) := by decide
    simp only [candidateWords, hd,List.map_flatMap,List.flatMap_assoc,List.flatMap_map,Function.comp_def,
      List.map_map,allChoices]
    congr 1
    ext c : 1
    congr 1
    ext x : 1
    rw [← ih,List.map_map]
    apply List.map_congr_left; intro z _
    have hh := digit_lemmas.2.2 (c,x)
    simp [seed,unpack,Nat.add_mul_div_left _ _ (by decide : 0 < 16),Nat.div_eq_of_lt hh.2,
      Nat.mod_eq_of_lt hh.2,hh.1,Function.comp_def]


def initialRows (k : ℕ) : List ℕ := (List.range (64^k)).filter (validWord k)

def rowSet (k : ℕ) (U : List ℕ) : Finset (Config k) := (U.map (row k)).toFinset
private theorem initial_spec (k : ℕ) : rowSet k (initialRows k) = configs k ∧
    ((initialRows k).map (row k)).Nodup := by
  constructor
  · ext p
    simp only [rowSet,List.mem_toFinset,List.mem_map,initialRows,List.mem_filter,List.mem_range,valid_iff]
    constructor
    · rintro ⟨x,⟨_,hx⟩,rfl⟩; exact hx
    · intro hp
      obtain ⟨h,hb⟩ := unpack_pack (b:=64) (by decide) _ _ digit_lemmas.1 p
      exact ⟨pack 64 colorCode p,⟨hb,by simpa only [row,h] using hp⟩,h⟩
  · apply List.Nodup.map_on _ ((List.nodup_range.filter _))
    intro a ha b hb he
    have h₁ := pack_unpacked (List.mem_range.mp (List.mem_filter.mp ha).1)
    have h₂ := pack_unpacked (List.mem_range.mp (List.mem_filter.mp hb).1)
    exact h₁.symm.trans ((congrArg (pack 64 colorCode) he).trans h₂)


def scoreRows (k s : ℕ) : List ℕ → ℕ
  | [] => 0
  | p::ps => (wordHit k p s).toNat + scoreRows k s ps

private theorem scoreRows_eq (k s : ℕ) (U : List ℕ) (h : (U.map (row k)).Nodup) :
    scoreRows k s U = score (rowSet k U) (seed k s) := by
  induction U with
  | nil => simp [scoreRows,score,rowSet]
  | cons p ps ih =>
    have hp := List.nodup_cons.mp h
    simp only [scoreRows,rowSet,List.map_cons,List.toFinset_cons] at *
    have hx : row k p ∉ (ps.map (row k)).toFinset := by simpa using hp.1
    by_cases hh : wordHit k p s = true
    · have ha := (wordHit_iff ..).mp hh
      simp [score,hh,ih hp.2,Finset.filter_insert,ha,hx,Finset.mem_filter,Nat.add_comm]
    · have ha := mt (wordHit_iff ..).mpr hh
      simp [score,hh,ih hp.2,Finset.filter_insert,ha]


def scan (scoreFn : ℕ → ℕ) : List ℕ → Option (ℕ × ℕ)
  | [] => none
  | a::xs => let z := scoreFn a; match scan scoreFn xs with
    | none => some (a,z)
    | some (s,t) => if z < t then some (s,t) else some (a,z)

private theorem scan_argmax {α : Type} (f : ℕ → α) (g : α → ℕ) (l : List ℕ) :
    (scan (g ∘ f) l).map (fun z => (f z.1,z.2)) = (((l.map f).argmax g).map fun a => (a,g a)) := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons,List.argmax_cons,scan]
    cases h₁ : scan (g ∘ f) xs with
    | none => simp [h₁] at ih ⊢; cases h₂ : (xs.map f).argmax g <;> simp_all
    | some p => obtain ⟨s,t⟩ := p; cases h₂ : (xs.map f).argmax g <;> simp_all [Function.comp_def]; split <;> simp_all

def select (k : ℕ) (U : List ℕ) : ℕ := ((scan (fun s => scoreRows k s U) (candidateWords k)).getD (0,0)).1
private theorem select_eq (k : ℕ) (U : List ℕ) (h : (U.map (row k)).Nodup) :
    seed k (select k U) = best (rowSet k U) := by
  let f := seed k
  let g := score (rowSet k U)
  have hf : (fun s => scoreRows k s U) = g ∘ f := funext fun s => scoreRows_eq k s U h
  have hx := scan_argmax f g (candidateWords k)
  change _ = (((candidateWords k).map (seed k)).argmax g).map _ at hx
  rw [candidateWords_eq] at hx
  simp only [select,hf,best]
  cases ha : (allChoices k).argmax g with
  | none => have he := mem_all (fun _ => (0,0) : Choice k); simp [List.argmax_eq_none.mp ha] at he
  | some b => cases he : scan (g ∘ f) (candidateWords k) <;> simp_all [g,f]

end TriangleCover.Words

namespace TriangleCover.Words

def survivors (k s : ℕ) (U : List ℕ) := U.filter fun p => !(wordHit k p s)
private theorem survivors_sub {k s : ℕ} {U : List ℕ} : (survivors k s U).Sublist U := List.filter_sublist
private theorem survivors_set (k s : ℕ) (U : List ℕ) :
    rowSet k (survivors k s U) = misses (rowSet k U) (seed k s) := by
  ext p
  simp only [rowSet,misses,survivors,List.mem_toFinset,List.mem_map,List.mem_filter,
    Bool.not_eq_true',Finset.mem_filter]
  constructor
  · rintro ⟨x,⟨hx,hn⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,mt (wordHit_iff k x s).mpr (by simp [hn])⟩
  · rintro ⟨⟨x,hx,rfl⟩,hn⟩
    exact ⟨x,⟨hx,Bool.eq_false_iff.mpr (mt (wordHit_iff k x s).mp hn)⟩,rfl⟩



def passes (k : ℕ) : ℕ → List ℕ → List ℕ × ℕ
  | 0, _ => ([], 0)
  | _+1, [] => ([], 0)
  | fuel+1, p::ps => let U := p::ps
                      let s := select k U
                      let tail := passes k fuel (survivors k s U)
                      (s::tail.1, (9^k+1)*U.length + tail.2)

private theorem passes_eq (k fuel : ℕ) (U : List ℕ) (h : (U.map (row k)).Nodup) :
    (passes k fuel U).1.map (seed k) = greedy (rowSet k U) fuel := by
  induction fuel generalizing U with
  | zero => rfl
  | succ f ih =>
    cases U with
    | nil => simp [passes,greedy,rowSet]
    | cons p ps =>
      let U := p::ps
      let s := select k U
      have he : rowSet k U ≠ ∅ := by simp [rowSet,U]
      have hn := (survivors_sub (k:=k) (s:=s) (U:=U)).map (row k) |>.nodup h
      change seed k s :: (passes k f (survivors k s U)).1.map (seed k) = greedy (rowSet k U) (f+1)
      rw [greedy,if_neg he,ih _ hn,survivors_set,select_eq k U h]

private theorem score_pos_of_nonempty {k : ℕ} {U : Finset (Config k)} (hU : U ⊆ configs k)
    (h : U.Nonempty) : 0 < score U (best U) := by
  obtain ⟨p,hp⟩ := h
  have hC : (choices p).Nonempty := Finset.card_pos.mp (by rw [count_choices (hU hp)]; positivity)
  obtain ⟨s,hs⟩ := hC
  exact (Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,hs⟩⟩).trans_le (best_le U s)

private theorem chosen_hits {k fuel : ℕ} {U : Finset (Config k)} (hU : U ⊆ configs k)
    {s : Choice k} (hs : s ∈ greedy U fuel) : ∃ p ∈ U, s ∈ choices p := by
  induction fuel generalizing U with
  | zero => simp [greedy] at hs
  | succ fuel ih =>
    by_cases he : U = ∅
    · simp [greedy,he] at hs
    · simp only [greedy,if_neg he,List.mem_cons] at hs
      rcases hs with rfl | h
      · obtain ⟨p,hp⟩ := Finset.card_pos.mp (score_pos_of_nonempty hU (Finset.nonempty_iff_ne_empty.mpr he))
        exact ⟨p,(Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hp).2⟩
      · obtain ⟨p,hp,hc⟩ := ih ((Finset.filter_subset ..).trans hU) h
        exact ⟨p,(Finset.mem_filter.mp hp).1,hc⟩

private theorem greedy_nodup {k fuel : ℕ} {U : Finset (Config k)} (hU : U ⊆ configs k) :
    (greedy U fuel).Nodup := by
  induction fuel generalizing U with
  | zero => simp [greedy]
  | succ f ih =>
    by_cases he : U = ∅
    · simp [greedy,he]
    · rw [greedy,if_neg he,List.nodup_cons]
      have hsub : misses U (best U) ⊆ configs k := (Finset.filter_subset ..).trans hU
      refine ⟨?_,ih hsub⟩
      intro h
      obtain ⟨p,hp,hc⟩ := chosen_hits hsub h
      exact (Finset.mem_filter.mp hp).2 hc

private theorem assignment_inj {k : ℕ} : Function.Injective (@assignment k) := by
  have absent (c x v : Fin 3) : (3 : Fin 4) ∉ localChoice c x v ↔ v=x := by
    by_cases h : v=x <;> simp [localChoice,h]
  have h : ∀ (s t : Seed), (∀ i, localChoice s.1 s.2 i = localChoice t.1 t.2 i) → s=t := by
    rintro ⟨c,x⟩ ⟨d,y⟩ he
    have xy : x=y := (absent d y x).mp ((he x) ▸ (absent c x x).mpr rfl)
    subst y
    have same := he x
    change localChoice c x x = localChoice d x x at same
    by_contra ne
    have cd : c.val ≠ d.val := fun e => ne (by rw [Fin.ext e])
    let a : Fin 4 := ⟨c.val,by have := c.isLt;omega⟩
    have ha : a ∈ localChoice d x x := by simp [localChoice,a,c.isLt,cd]
    have hn : a ∉ localChoice c x x := by simp [localChoice,a]
    exact hn (same ▸ ha)
  intro s t he
  exact funext fun i => h _ _ (fun v => congrFun he (i,v))



def table (k : ℕ) : List ℕ := (passes k (9^k*(18*k)+1) (initialRows k)).1

theorem table_correct (k : ℕ) : (table k).map (assignment ∘ seed k) = blockFamily k := by
  obtain ⟨hs,hn⟩ := initial_spec k
  let l := greedy (configs k) (9^k*(18*k)+1)
  have hd : (l.map assignment).Nodup := (greedy_nodup (fun _ h => h)).map assignment_inj
  have he := passes_eq k (9^k*(18*k)+1) _ hn
  rw [hs] at he
  rw [table, ← List.map_map,he,blockFamily]
  exact (List.Nodup.dedup hd).symm

@[simp] theorem candidateWords_len (k : ℕ) : (candidateWords k).length = 9^k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [candidateWords,seedDigits,ih,pow_succ]; omega

end TriangleCover.Words

namespace TriangleRAM
open MinrankTW
abbrev Mem := ℕ → ℕ


def Op.instr : Op → Instr
  | .const i v => .const i v | .add i j k => .add i j k | .sub i j k => .sub i j k
  | .half i j => .half i j | .load i j => .load i j | .store i j => .store i j

def Op.exec (p : Op) (m : Mem) : Mem :=
  match p with
  | .const i v => Function.update m i v
  | .add i j k => Function.update m i (m j+m k)
  | .sub i j k => Function.update m i (m j-m k)
  | .half i j => Function.update m i (m j / 2)
  | .load i j => Function.update m i (m (m j))
  | .store i j => Function.update m (m i) (m j)
def Op.cost (p : Op) (m : Mem) : ℕ := stepCost [p.instr] ⟨0,m⟩


def Cmd.size : Cmd → ℕ
  | .skip => 0 | .op _ => 1 | .seq a b => a.size + b.size
  | .branch _ z n => 1 + n.size + 1 + z.size | .whileNZ _ b => 1 + b.size + 1

def Cmd.code : Cmd → ℕ → List Instr
  | .skip, _ => [] | .op p, _ => [p.instr]
  | .seq a b, pc => a.code pc ++ b.code (pc + a.size)
  | .branch r z n, pc => [.jz r (pc+1+n.size+1)] ++ n.code (pc+1) ++
      [.jz 15 (pc + (.branch r z n : Cmd).size)] ++ z.code (pc+1+n.size+1)
  | .whileNZ r b, pc => [.jz r (pc + (.whileNZ r b : Cmd).size)] ++ b.code (pc+1) ++ [.jz 15 pc]

@[simp] theorem Cmd.length_code (s : Cmd) (pc : ℕ) : (s.code pc).length = s.size := by
  induction s generalizing pc <;> simp [Cmd.code, Cmd.size, *] <;> omega


def AtCode (P : List Instr) (pc : ℕ) (l : List Instr) : Prop :=
  ∃ u v : List Instr, u.length = pc ∧ P = u ++ l ++ v

theorem AtCode.left {P pc a b} (h : AtCode P pc (a++b)) : AtCode P pc a := by
  rcases h with ⟨u,v,h,rfl⟩; exact ⟨u,b++v,h,by simp [List.append_assoc]⟩
theorem AtCode.right {P pc a b} (h : AtCode P pc (a++b)) : AtCode P (pc+a.length) b := by
  rcases h with ⟨u,v,h,rfl⟩; exact ⟨u++a,v,by simp [h],by simp [List.append_assoc]⟩
theorem AtCode.single {P pc i} (h : AtCode P pc [i]) : P[pc]? = some i := by
  rcases h with ⟨u,v,rfl,rfl⟩; simp [List.append_assoc]

theorem run_add (P : List Instr) (c : Config) (s t : ℕ) : run P c (s+t) = run P (run P c s) t := by
  induction s generalizing c with
  | zero => simp [run]
  | succ s ih => rw [Nat.succ_add]; exact ih _

theorem runCost_add (P : List Instr) (c : Config) (s t : ℕ) :
    runCost P c (s+t) = runCost P c s + runCost P (run P c s) t := by
  induction s generalizing c with
  | zero => simp [runCost,run]
  | succ s ih => rw [Nat.succ_add]; simp only [runCost,run,ih,Nat.add_assoc]


def Reach (P : List Instr) (pc : ℕ) (m : Mem) (pc' : ℕ) (m' : Mem) (B : ℕ) : Prop :=
  ∃ t, run P ⟨pc,m⟩ t = ⟨pc',m'⟩ ∧ runCost P ⟨pc,m⟩ t ≤ B

theorem Reach.refl (P pc m) : Reach P pc m pc m 0 := ⟨0,rfl,Nat.le_refl _⟩
theorem Reach.trans {P pc m pc' m' pc'' m'' B D} (h : Reach P pc m pc' m' B)
    (k : Reach P pc' m' pc'' m'' D) : Reach P pc m pc'' m'' (B+D) := by
  rcases h with ⟨s,hs,hb⟩; rcases k with ⟨t,ht,hd⟩
  exact ⟨s+t,by rwa [run_add,hs],by rw [runCost_add,hs]; omega⟩

theorem Reach.weaken {P pc m pc' m' B D} (h : Reach P pc m pc' m' B) (hBD : B ≤ D) :
    Reach P pc m pc' m' D := by rcases h with ⟨s,h,k⟩; exact ⟨s,h,k.trans hBD⟩

def Runs (s : Cmd) (pc : ℕ) (m m' : Mem) (B : ℕ) : Prop :=
  ∀ P, AtCode P pc (s.code pc) → Reach P pc m (pc+s.size) m' B

theorem Runs.weaken {s pc m m' B D} (h : Runs s pc m m' B) (hb : B ≤ D) : Runs s pc m m' D :=
  fun P hp => (h P hp).weaken hb

theorem skip_runs (pc m) : Runs .skip pc m m 0 := fun P _ => Reach.refl P pc m

theorem op_runs (p : Op) (pc : ℕ) (m : Mem) : Runs (.op p) pc m (p.exec m) (p.cost m) := by
  intro P h
  have hstep : step P ⟨pc,m⟩ = ⟨pc+1, p.exec m⟩ := by
    unfold step
    rw [h.single]
    cases p <;> rfl
  have hcost : stepCost P ⟨pc,m⟩ = p.cost m := by
    unfold stepCost
    rw [h.single]
    cases p <;> rfl
  exact ⟨1, hstep, by change stepCost P ⟨pc,m⟩ + 0 ≤ p.cost m; rw [Nat.add_zero,hcost]⟩

theorem seq_runs {a b pc m m' m'' B D} (ha : Runs a pc m m' B)
    (hb : Runs b (pc+a.size) m' m'' D) : Runs (.seq a b) pc m m'' (B+D) := by
  intro P h; change AtCode P pc (_ ++ _) at h
  have hbr := h.right; rw [Cmd.length_code] at hbr
  simpa [Cmd.size,Nat.add_assoc] using (ha P h.left).trans (hb P hbr)


def jc (r dst : ℕ) (m : Mem) := 1 + logLen r + logLen dst + logLen (m r)
private theorem jump {P pc m r dst} (h : AtCode P pc [.jz r dst]) :
    Reach P pc m (if m r = 0 then dst else pc+1) m (jc r dst m) := by
  have hh := h.single
  refine ⟨1,?_,?_⟩ <;> by_cases e : m r = 0 <;> simp [jc,run,runCost,step,stepCost,hh,e]

theorem branch_zero {r z n pc m m' B} (hm : m r = 0)
    (hz : Runs z (pc+1+n.size+1) m m' B) :
    Runs (.branch r z n) pc m m' (jc r (pc+1+n.size+1) m + B) := by
  intro P h; change AtCode P pc ((([_] ++ _) ++ [_]) ++ _) at h
  have h₁ := jump (m:=m) h.left.left.left; simp [hm] at h₁
  have h₂ := h.right; simp only [List.length_append, List.length_singleton, Cmd.length_code] at h₂
  have hp : pc + (1+n.size+1) = pc+1+n.size+1 := by omega
  rw [hp] at h₂
  simpa [Cmd.size,Nat.add_assoc] using h₁.trans (hz P h₂)

theorem branch_nonzero {r z n pc m m' B} (hm : m r ≠ 0) (h15 : m' 15 = 0)
    (hn : Runs n (pc+1) m m' B) :
    Runs (.branch r z n) pc m m' (jc r (pc+1+n.size+1) m + B + jc 15 (pc+(.branch r z n : Cmd).size) m') := by
  intro P h; change AtCode P pc ((([_] ++ _) ++ [_]) ++ _) at h
  have h₁ := jump (m:=m) h.left.left.left; simp [hm] at h₁
  have h₂ := h.left.left.right; simp only [List.length_singleton] at h₂
  have hj := h.left.right; simp only [List.length_append,List.length_singleton,Cmd.length_code] at hj
  have h₃ := jump (m:=m') hj; simp [h15] at h₃
  simpa [Nat.add_assoc] using (h₁.trans (hn P h₂)).trans (by simpa [Nat.add_assoc] using h₃)

theorem while_zero {r b pc m} (hm : m r = 0) :
    Runs (.whileNZ r b) pc m m (jc r (pc+(.whileNZ r b : Cmd).size) m) := by
  intro P h; change AtCode P pc (([_] ++ _) ++ [_]) at h
  simpa [hm] using jump (m:=m) h.left.left

theorem while_step {r b pc m m' m'' B D} (hm : m r ≠ 0) (h15 : m' 15 = 0)
    (hb : Runs b (pc+1) m m' B) (hr : Runs (.whileNZ r b) pc m' m'' D) :
    Runs (.whileNZ r b) pc m m'' (jc r (pc+(.whileNZ r b : Cmd).size) m + B + jc 15 pc m' + D) := by
  intro P h; have hh := h; change AtCode P pc (([_] ++ _) ++ [_]) at hh
  have h₁ := jump (m:=m) hh.left.left; simp [hm] at h₁
  have h₂ := hh.left.right; simp only [List.length_singleton] at h₂
  have hj := hh.right; simp only [List.length_append,List.length_singleton,Cmd.length_code] at hj
  have h₃ := jump (m:=m') hj; simp [h15] at h₃
  exact ((h₁.trans (hb P h₂)).trans (by simpa [Nat.add_assoc] using h₃)).trans (hr P h)



def Op.words : Op → Mem → List ℕ
  | .const i v, _ => [i,v]
  | .add i j k, m => [i,j,k,m j,m k,m j + m k]
  | .sub i j k, m => [i,j,k,m j,m k,m j - m k]
  | .half i j, m => [i,j,m j,m j / 2]
  | .load i j, m => [i,j,m j,m (m j)]
  | .store i j, m => [i,j,m i,m j]

theorem Op.cost_le (p : Op) (m : Mem) {K : ℕ} (h : ∀ x ∈ p.words m, logLen x ≤ K) :
    p.cost m ≤ 1 + 6*K := by
  have sumH := List.sum_le_card_nsmul ((p.words m).map logLen) K (fun z hz => by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz; exact h _ hv)
  simp only [List.length_map,nsmul_eq_mul] at sumH
  have len : (p.words m).length ≤ 6 := by cases p <;> exact Nat.le_of_ble_eq_true rfl
  refine Nat.le_trans ?_ (Nat.add_le_add_left (sumH.trans (Nat.mul_le_mul_right K len)) 1)
  cases p <;> simp only [Op.cost,Op.instr,stepCost, List.getElem?_cons_zero, Op.words,
    List.map_cons, List.map_nil, List.sum_cons,List.sum_nil,Nat.add_zero,Nat.add_assoc,le_refl]

@[simp] theorem exec_const (i v : ℕ) (m : Mem) : (Op.const i v).exec m = Function.update m i v := rfl
@[simp] theorem exec_add (i j k : ℕ) (m : Mem) : (Op.add i j k).exec m = Function.update m i (m j + m k) := rfl
@[simp] theorem exec_sub (i j k : ℕ) (m : Mem) : (Op.sub i j k).exec m = Function.update m i (m j - m k) := rfl
@[simp] theorem exec_half (i j : ℕ) (m : Mem) : (Op.half i j).exec m = Function.update m i (m j / 2) := rfl
@[simp] theorem exec_load (i j : ℕ) (m : Mem) : (Op.load i j).exec m = Function.update m i (m (m j)) := rfl
@[simp] theorem exec_store (i j : ℕ) (m : Mem) : (Op.store i j).exec m = Function.update m (m i) (m j) := rfl


def linear : List Op → Cmd
  | [] => .skip
  | a :: as => .seq (.op a) (linear as)
def linearCost : List Op → Mem → ℕ
  | [], _ => 0
  | a :: as, m => a.cost m + linearCost as (a.exec m)
@[simp] theorem linear_size (as : List Op) : (linear as).size = as.length := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [linear,Cmd.size,ih,Nat.add_comm]
theorem linear_runs (as : List Op) (pc : ℕ) (m : Mem) :
    Runs (linear as) pc m (as.foldl (fun w a => a.exec w) m) (linearCost as m) := by
  induction as generalizing pc m with
  | nil => exact skip_runs pc m
  | cons a as ih => exact seq_runs (op_runs a pc m) (ih _ _)

open FasterExactColoring.ThreeColor

def asProgram (P : List Instr) : Program := P.map Sum.inl

@[simp] theorem core_asProgram (P : List Instr) : coreProgram (asProgram P) = P := by
  induction P with
  | nil => rfl
  | cons a l ih => change a :: coreProgram (asProgram l) = _; simp [ih]

theorem deterministic_asProgram (P : List Instr) : deterministic (asProgram P) := by
  intro x hx; obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx; exact ⟨j,rfl⟩

private theorem step_asProgram (P : List Instr) (b : Bool) (c : Config) :
    FasterExactColoring.ThreeColor.step (asProgram P) b c = MinrankTW.step P c := by
  unfold FasterExactColoring.ThreeColor.step
  cases h : P[c.pc]? <;> simp [asProgram,List.getElem?_map,h,show ∀ l, coreProgram (List.map Sum.inl l) = l from core_asProgram]

private theorem charge_asProgram (P : List Instr) (c : Config) :
    FasterExactColoring.ThreeColor.stepCost (asProgram P) c = MinrankTW.stepCost P c := by
  unfold FasterExactColoring.ThreeColor.stepCost
  cases h : P[c.pc]? <;> simp [asProgram,List.getElem?_map,h,show ∀ l, coreProgram (List.map Sum.inl l) = l from core_asProgram]

theorem execute_asProgram (P : List Instr) (x : List ℕ) (bits : ℕ → Bool) (t : ℕ) :
    execute (asProgram P) x bits t =
      (run P ⟨0,initialMemory x⟩ t, runCost P ⟨0,initialMemory x⟩ t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [execute,ih,step_asProgram,charge_asProgram]
    rw [run_add P _ t 1,runCost_add P _ t 1]
    simp [run,runCost]



theorem runWithin_of_runs {s : Cmd} {x : List ℕ} {m : Mem} {B : ℕ} {budget : ℝ} {Q : List ℕ → Prop}
    (h : Runs s 0 (initialMemory x) m B)
    (hc : (inputCost x + B + outputCost ⟨s.size,m⟩ : ℕ) ≤ budget)
    (hq : Q (output ⟨s.size,m⟩)) : runWithin (asProgram (s.code 0)) x budget Q := by
  have hh := h (s.code 0) ⟨[],[],rfl,by simp⟩
  obtain ⟨t,ht,hB⟩ := hh; simp only [Nat.zero_add] at ht
  refine ⟨t,?_⟩; simp only [execute_asProgram,ht]
  refine ⟨Or.inl ?_,?_,hq⟩
  · apply List.getElem?_eq_none; simp [asProgram]
  · exact le_trans (by exact_mod_cast Nat.add_le_add_right (Nat.add_le_add_left hB _) _) hc

end TriangleRAM

set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace TriangleRAM.WordTest
open MinrankTW



def Bounded (h : ℕ) (m : Mem) := ∀ i, m i ≤ h
def literals : Op → List ℕ
  | .const i v => [i,v] | .add i j k | .sub i j k => [i,j,k]
  | .half i j | .load i j | .store i j => [i,j]

theorem logLen_num (x : ℕ) : logLen x ≤ x+1 := Nat.add_le_add_right (Nat.size_le.mpr Nat.lt_two_pow_self) 1

theorem op_pre_bound {p : Op} {m : Mem} {h : ℕ} (h₁ : Bounded h m)
    (h₂ : ∀ x ∈ literals p, x ≤ h) : p.cost m ≤ 13*(h+1) ∧ Bounded (2*h) (p.exec m) := by
  have lin {t : ℕ} : t ≤ h → t ≤ 2*h := fun x => x.trans (by omega)
  have hw (x : ℕ) (hx : x ∈ p.words m) : x ≤ 2*h := by
    cases p <;> simp only [Op.words,List.mem_cons,List.not_mem_nil, or_false] at hx <;>
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | exact lin (h₁ _) |
        exact (Nat.add_le_add (h₁ _) (h₁ _)).trans_eq (Nat.two_mul _).symm |
        exact lin ((Nat.sub_le ..).trans (h₁ _)) | exact lin ((Nat.div_le_self ..).trans (h₁ _)) | exact lin (h₂ _ (by simp [literals]))
  constructor
  · refine (p.cost_le m (K:=2*h+1) ?_).trans (by omega)
    exact fun x hx => (logLen_num x).trans (Nat.add_le_add_right (hw x hx) 1)
  · intro i
    cases p <;> simp only [Op.exec,Function.update_apply] <;> split <;>
      first | exact lin (h₁ _) |
        exact (Nat.add_le_add (h₁ _) (h₁ _)).trans_eq (Nat.two_mul _).symm |
        exact lin ((Nat.sub_le ..).trans (h₁ _)) | exact lin ((Nat.div_le_self ..).trans (h₁ _)) | exact lin (h₂ _ (by simp [literals]))

theorem linear_pre_bound (ops : List Op) {m : Mem} {h : ℕ} (h₁ : Bounded h m)
    (h₂ : ∀ p ∈ ops, ∀ x ∈ literals p, x ≤ h) : linearCost ops m ≤ 13*(h+1)*3^ops.length := by
  induction ops generalizing m h with
  | nil => simp [linearCost]
  | cons p ps ih =>
    obtain ⟨hcost,hb⟩ := op_pre_bound h₁ (h₂ p (by simp))
    have hh := ih hb (fun q hq x hx => le_trans (h₂ _ (List.mem_cons_of_mem _ hq) _ hx) (by omega))
    have hpow : 1 ≤ 3^ps.length := one_le_pow₀ (by decide : (1:ℕ) ≤ 3)
    simp only [linearCost,List.length_cons,pow_succ]
    nlinarith




def body : List Op := [
  .half 37 33,.half 37 37,.half 37 37,.half 37 37,.half 37 37,.half 37 37,
  .add 39 37 37,.add 39 39 39,.add 39 39 39,.add 39 39 39,.add 39 39 39,.add 39 39 39,.sub 39 33 39,
  .half 38 34,.half 38 38,.half 38 38,.half 38 38,
  .add 40 38 38,.add 40 40 40,.add 40 40 40,.add 40 40 40,.sub 40 34 40,
  .add 39 39 39,.add 39 39 39,.add 39 39 39,.add 39 39 39,
  .add 39 39 40,.add 39 39 41,.load 39 39,.add 36 36 39,.sub 36 36 35,
  .add 33 37 15,.add 34 38 15,.sub 32 32 35]

def nxt (m : Mem) : Mem := body.foldl (fun w op => op.exec w) m

def Table (f : ℕ → ℕ → Bool) (m : Mem) := ∀ a < 64, ∀ b < 16, m (1024+16*a+b) = (f a b).toNat
def Frame (m m' : Mem) := ∀ i, (i < 32 ∨ 40 < i) → m' i = m i


private def lowWrite : Op → Bool
  | .store .. => false
  | .const d _ | .half d _ | .load d _ | .add d .. | .sub d .. => 32 ≤ d && d ≤ 40

private theorem keeps {l : List Op} (hl : l.all lowWrite = true) (m : Mem) :
    Frame m (l.foldl (fun st op => op.exec st) m) := by
  induction l generalizing m with
  | nil => exact fun _ _ => rfl
  | cons op l ih =>
    have h : lowWrite op = true ∧ l.all lowWrite = true := Bool.and_eq_true_iff.mp hl
    intro j hj
    rw [List.foldl_cons, ih h.2 _ j hj]
    cases op <;> simp only [lowWrite,Bool.and_eq_true,decide_eq_true_eq,Bool.false_eq_true] at h <;>
      simp only [Op.exec] <;> first | exact False.elim h.1 | exact Function.update_of_ne (by omega) _ _

private def evalOps (l : List Op) (m : Mem) := l.foldl (fun (st : Mem) (op : Op) => op.exec st) m
private def half6 (i j : ℕ) : List Op := [.half i j,.half i i,.half i i,.half i i,.half i i,.half i i]
private theorem half6_eval (m : Mem) (i j : ℕ) : evalOps (half6 i j) m = Function.update m i (m j/64) := by
  simp only [evalOps,half6,List.foldl_cons,List.foldl_nil,exec_half,Function.update_self,Function.update_idem,Nat.div_div_eq_div_mul]
  all_goals first | rfl | (apply congrArg (Function.update m i); omega)
private def half4 (i j : ℕ) : List Op := [.half i j,.half i i,.half i i,.half i i]
private theorem half4_eval (m : Mem) (i j : ℕ) : evalOps (half4 i j) m = Function.update m i (m j/16) := by
  simp only [evalOps,half4,List.foldl_cons,List.foldl_nil,exec_half,Function.update_self,Function.update_idem,Nat.div_div_eq_div_mul]
  all_goals first | rfl | (apply congrArg (Function.update m i); omega)
private def add6 (i j : ℕ) : List Op := [.add i j j,.add i i i,.add i i i,.add i i i,.add i i i,.add i i i]
private theorem add6_eval (m : Mem) (i j : ℕ) : evalOps (add6 i j) m = Function.update m i (64*(m j)) := by
  simp only [evalOps,add6,List.foldl_cons,List.foldl_nil,exec_add,Function.update_self,Function.update_idem,Nat.div_div_eq_div_mul]
  all_goals first | rfl | (apply congrArg (Function.update m i); omega)
private def add4 (i j : ℕ) : List Op := [.add i j j,.add i i i,.add i i i,.add i i i]
private theorem add4_eval (m : Mem) (i j : ℕ) : evalOps (add4 i j) m = Function.update m i (16*(m j)) := by
  simp only [evalOps,add4,List.foldl_cons,List.foldl_nil,exec_add,Function.update_self,Function.update_idem,Nat.div_div_eq_div_mul]
  all_goals first | rfl | (apply congrArg (Function.update m i); omega)
private def pre (m : Mem) := evalOps [ .add 39 39 40,.add 39 39 41 ]
  (evalOps (add4 39 39) (evalOps [.sub 40 34 40] (evalOps (add4 40 38) (evalOps (half4 38 34)
  (evalOps [.sub 39 33 39] (evalOps (add6 39 37) (evalOps (half6 37 33) m)))))))
private def qm (m : Mem) : Mem :=
  let x := m 33; let y := m 34
  let m := Function.update m 37 (x/64)
  let m := Function.update m 38 (y/16)
  let m := Function.update m 40 (y%16)
  Function.update m 39 (16*(x%64)+y%16+m 41)

private theorem pre_spec (m : Mem) : pre m = qm m := by
  unfold pre
  rw [half6_eval,add6_eval,half4_eval,add4_eval,add4_eval]
  funext i
  simp only [evalOps,List.foldl_cons,List.foldl_nil,exec_add,exec_sub,qm,Function.update_apply]
  simp only [reduceCtorEq, Nat.reduceEqDiff, ↓reduceIte] 
  by_cases a : i=39
  · subst i; simp; omega
  simp only [a, if_false]
  by_cases d : i=40
  · subst i; simp; omega
  simp only [d, if_false]

private theorem pre_frame (m : Mem) : Frame m (pre m) := by
  rw [pre_spec]; intro i hi
  have a : i ≠ 37 := by omega
  have b : i ≠ 38 := by omega
  have c : i ≠ 39 := by omega
  have d : i ≠ 40 := by omega
  simp only [qm, Function.update_of_ne a, Function.update_of_ne b, Function.update_of_ne c, Function.update_of_ne d]

private theorem next_spec (m : Mem) (f : ℕ → ℕ → Bool) (b : Bool) (h15 : m 15=0)
    (h35 : m 35=1) (h36 : m 36=b.toNat) (h41 : m 41=1024) (ht : Table f m) :
    Frame m (nxt m) ∧ nxt m 32 = m 32-1 ∧ nxt m 33=m 33/64 ∧ nxt m 34=m 34/16 ∧ nxt m 35=1 ∧
    nxt m 36=(b && f (m 33%64) (m 34%16)).toNat ∧ nxt m 37=m 33/64 ∧ nxt m 38=m 34/16 ∧
    nxt m 39=(f (m 33%64) (m 34%16)).toNat ∧ nxt m 40=m 34%16 := by
  let x := m 33; let y := m 34
  let mid := qm m
  have mk : mid 39 = 1024+16*(x%64)+y%16 := by simp [mid,qm,Function.update_apply,h41];omega
  have q : mid (mid 39) = (f (x%64) (y%16)).toNat := by
    rw [mk]; exact ((pre_spec m) ▸ pre_frame m (1024+16*(x%64)+y%16) (Or.inr (by omega))).trans
      (ht _ (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ (by decide)))
  have q15 : mid 15 = 0 := h15
  have q35 : mid 35 = 1 := h35
  have q36 : mid 36 = b.toNat := h36
  have q32 : mid 32 = m 32 := rfl
  have q37 : mid 37 = x/64 := rfl
  have q38 : mid 38 = y/16 := rfl
  have q40 : mid 40 = y%16 := rfl
  have tailBody : nxt m = evalOps [.load 39 39,.add 36 36 39,.sub 36 36 35,.add 33 37 15,.add 34 38 15,.sub 32 32 35] mid := by
    rw [show mid=pre m from (pre_spec m).symm]; rfl
  refine ⟨keeps (l:=body) (by decide) m, ?_⟩
  rw [tailBody]
  generalize mid = w at q15 q35 q36 q32 q37 q38 q40 q ⊢
  have hbool (a c : Bool) : a.toNat+c.toNat-1=(a && c).toNat := by cases a <;> cases c <;> decide
  simp only [evalOps,List.foldl_cons,List.foldl_nil,exec_load,exec_add,exec_sub,Function.update_apply,
    Nat.reduceEqDiff,↓reduceIte,q,q15,q35,q36,q32,q37,q38,q40,hbool,Nat.add_zero,x,y,eq_self,and_self]

def digitPredicate (f : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0,_,_ => true
  | k+1,p,s => f (p%64) (s%16) && digitPredicate f k (p/64) (s/16)

def loop : Cmd := .whileNZ 32 (linear body)
def exitBound (h pc : ℕ) := 1 + logLen 32 + logLen (pc+loop.size) + (h+1)
def iterBound (h pc : ℕ) := exitBound h pc + 13*(h+1)*3^body.length + (1+logLen 15+logLen pc+1)



theorem run_word_loop (f : ℕ → ℕ → Bool) {pc h : ℕ} (H : 2048 ≤ h) (k : ℕ) (m : Mem)
    (b : Bool) (hm : Bounded h m) (hk : m 32=k) (h15 : m 15=0) (h35 : m 35=1)
    (h36 : m 36=b.toNat) (h41 : m 41=1024) (ht : Table f m) :
    ∃ w, Frame m w ∧ Bounded h w ∧ w 36 = (b && digitPredicate f k (m 33) (m 34)).toNat ∧
      Runs loop pc m w (k*iterBound h pc+exitBound h pc) := by
  have hex : jc 32 (pc+loop.size) m ≤ exitBound h pc := by
    have hb := (logLen_num (m 32)).trans (Nat.add_le_add_right (hm _) 1)
    simp only [jc,exitBound]; omega
  induction k generalizing m b with
  | zero =>
    refine ⟨m,fun _ _ => rfl, hm,by simpa [digitPredicate] using h36,?_⟩
    simpa [loop] using (while_zero (b:=linear body) (pc:=pc) hk).weaken hex
  | succ k ih =>
    obtain ⟨fr,hk',hp',hs',h35',hb',h37',h38',h39',h40'⟩ := next_spec m f b h15 h35 h36 h41 ht
    have zn := (fr 15 (Or.inl (by decide))).trans h15
    have z41 := (fr 41 (Or.inr (by decide))).trans h41
    have th : Table f (nxt m) := fun a ha s hs => (fr _ (Or.inr (by (clear * - ha hs; omega) ))).trans (ht a ha s hs)
    have bm : Bounded h (nxt m) := by
      intro i
      by_cases hi : i < 32 ∨ 40 < i
      · rw [fr _ hi]; exact hm _
      have hlo : 32 ≤ i := by omega
      have hhi : i ≤ 40 := by omega
      interval_cases i <;> simp only [hk',hp',hs',h35',hb',h37',h38',h39',h40']
      all_goals first | exact (Nat.sub_le ..).trans (hm _) | exact (Nat.div_le_self ..).trans (hm _)
                      | exact Nat.le_trans (by apply Bool.toNat_le) (by omega)
                      | omega
    have hx := ih (nxt m) (b && f (m 33%64) (m 34%16)) bm (by (clear * - hk hk'; omega) ) zn h35' hb' z41 th (by
      have q := (logLen_num (nxt m 32)).trans (Nat.add_le_add_right (bm _) 1)
      simp only [jc,exitBound]; omega)
    obtain ⟨v,fr',bv,hv,hr⟩ := hx
    refine ⟨v,fun i hi => (fr' i hi).trans (fr i hi),bv,?_,?_⟩
    · simpa [digitPredicate,hp',hs',Bool.and_assoc] using hv
    · have Hc := linear_pre_bound body hm (fun op hop x hx => le_trans (show x ≤ 2048 from
          (show ∀ p ∈ body, ∀ x ∈ literals p, x ≤ 2048 by decide) _ hop _ hx) H)
      have hh := while_step (pc:=pc) (b:=linear body) (r:=32) (m:=m) (m':=nxt m)
        (show m 32 ≠ 0 by omega) zn (linear_runs body (pc+1) m) hr
      apply hh.weaken
      have hback : jc 15 pc (nxt m) = 1 + logLen 15 + logLen pc + 1 := by simp [jc,zn,logLen]
      change jc 32 (pc+loop.size) m + linearCost body m + jc 15 pc (nxt m) +
        (k*iterBound h pc+exitBound h pc) ≤ _
      rw [hback,Nat.succ_mul]
      dsimp only [iterBound] at *
      omega


def initOps (f : ℕ → ℕ → Bool) (k : ℕ) : List Op :=
  (List.range k).map (fun i => .const (1024+i) (f (i/16) (i%16)).toNat)
def loaded (f : ℕ → ℕ → Bool) (k : ℕ) (m : Mem) : Mem := fun i =>
  if 1024 ≤ i ∧ i < 1024+k then (f ((i-1024)/16) ((i-1024)%16)).toNat else m i

private theorem load_effect (f : ℕ → ℕ → Bool) (k : ℕ) (m : Mem) :
    (initOps f k).foldl (fun w op => op.exec w) m = loaded f k m := by
  induction k with
  | zero => funext i; simp [initOps,loaded]
  | succ k ih =>
    simp only [initOps,List.range_succ,List.map_append,List.map_cons,List.map_nil,List.foldl_append,List.foldl_cons,List.foldl_nil] at *
    rw [ih]
    funext i
    simp only [exec_const,Function.update_apply,loaded]
    split <;> rename_i hh
    · subst i; simp
    · split <;> split <;> simp_all <;> omega

theorem run_install (f : ℕ → ℕ → Bool) (pc : ℕ) {h : ℕ} (H : 2048 ≤ h) (m : Mem)
    (hm : Bounded h m) :
    let w := loaded f 1024 m
    Table f w ∧ Bounded h w ∧ (∀ i < 1024, w i = m i) ∧
      Runs (linear (initOps f 1024)) pc m w (13*(h+1)*3^1024) := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · intro a ha b hb
    simp [loaded,show 1024+16*a+b-1024 = 16*a+b by omega,
      show (16*a+b)/16 = a by omega,show (16*a+b)%16 = b by omega,show 1024+16*a+b < 1024+1024 by omega] <;> omega
  · intro i; simp only [loaded]; split <;> first | exact (Nat.le_trans (by apply Bool.toNat_le) (by omega)) | exact hm _
  · intro i hi; simp [loaded,show ¬1024 ≤ i by omega]
  · have hh := linear_runs (initOps f 1024) pc m
    rw [load_effect] at hh
    apply hh.weaken
    apply (linear_pre_bound _ hm ?_).trans (by simp [initOps])
    intro op hop x hx
    simp only [initOps,List.mem_map,List.mem_range] at hop
    obtain ⟨a,ha,rfl⟩ := hop
    simp [literals] at hx
    rcases hx with rfl|rfl
    · omega
    · exact (Nat.le_trans (by apply Bool.toNat_le) (by omega))
end TriangleRAM.WordTest

namespace TriangleCover.Words
open TriangleRAM TriangleRAM.WordTest

private theorem digitPredicate_local (k p s : ℕ) : digitPredicate localHit k p s = wordHit k p s := by
  induction k generalizing p s with
  | zero => rfl
  | succ k ih => simp only [digitPredicate,wordHit,ih]


theorem charged_wordHit (pc h : ℕ) (H : 2048 ≤ h) (k : ℕ) (m : Mem)
    (hm : Bounded h m) (hk : m 32=k) (h15 : m 15=0) (h35 : m 35=1)
    (h36 : m 36=1) (h41 : m 41=1024) (ht : Table localHit m) :
    ∃ w, Frame m w ∧ Bounded h w ∧ w 36 = (wordHit k (m 33) (m 34)).toNat ∧
      Runs loop pc m w (k*iterBound h pc+exitBound h pc) := by
  simpa [digitPredicate_local] using run_word_loop localHit H k m true hm hk h15 h35 h36 h41 ht

end TriangleCover.Words



namespace TrianglePrep
open TriangleRAM
def Holds (m : Mem) (a : ℕ) (xs : List ℕ) := ∀ i (hi : i < xs.length), m (a+i) = xs[i]

end TrianglePrep
namespace TrianglePrep.RowScan
open TriangleRAM
abbrev Effect (m w : Mem) (b : Bool) : Prop := Treg2
  (w 90 = m 90+1)
  (w 91 = m 91+b.toNat)
  (w 99 = m 99-1)
  (w (m 91)=m 90)
  (∀ i, (i < 32 ∨ i > 40) → i ≠ 90 → i ≠ 91 → i ≠ 99 → i ≠ m 91 → w i = m i)




end TrianglePrep.RowScan
namespace TriangleLocal
open TriangleRAM TriangleRAM.WordTest TriangleCover.Words
open TrianglePrep (Holds)
def spaceEnd (b k : ℕ) := b+1+k*9^k+64^k
def fuel (k : ℕ) := 9^k*(18*k)+1
abbrev Ready (m : Mem) (b k : ℕ) : Prop := Treg3
  (Table localHit m)
  (m 41=1024)
  (m 64=k)
  (b ≤ m 120)
  (m 121=9^k)
  (Holds m (m 120) (candidateWords k))
  (m 73=m 120+9^k)
  (m 74=(initialRows k).length)
  (Holds m (m 73) (initialRows k))
  (m 130=m 73+(initialRows k).length)
  (m 130 ≤ spaceEnd b k)
  (m 131=fuel k)



end TriangleLocal

namespace TrianglePrep
open TriangleRAM TriangleRAM.WordTest MinrankTW


def Safe (a n j : ℕ) := (j < 90 ∨ 99 < j) ∧ (j < a ∨ a+n ≤ j)
private theorem outside_reg {i lo hi j : ℕ} (ho : i < lo ∨ hi < i) (hl : lo ≤ j) (hj : j ≤ hi) : i ≠ j := by omega
private theorem heap_hi {j i : ℕ} (h : 4096 ≤ i) (hj : j < 4096) : i ≠ j := (hj.trans_le h).ne.symm
private theorem heap_lo {j i : ℕ} (h : 4096 ≤ i) (hj : j < 4096) : j ≠ i := (hj.trans_le h).ne
private theorem next_ranges {a R r N i : ℕ} (h : R ≤ N) (hi : i<a ∨ a+(r+1)*N ≤ i) :
    (i<a+R ∨ a+R+r*N ≤ i) ∧ (i<a ∨ a+R ≤ i) := by
  rw [Nat.succ_mul] at hi; omega
private theorem loop_shape (pc : ℕ) (a b : Cmd) : (pc+1)+a.size+b.size+1=pc+(.whileNZ 98 (.seq a b) : Cmd).size := by
  simp only [Cmd.size]; omega

def Frame (a n : ℕ) (m w : Mem) := ∀ j, Safe a n j → w j = m j

theorem holds_nil (m a) : Holds m a [] := by simp [Holds]
theorem holds_cons {m a x xs} : Holds m a (x::xs) ↔ m a = x ∧ Holds m (a+1) xs := by
  constructor
  · intro h; constructor
    · exact (show m (a+0) = x from h 0 (by simp))
    · intro i hi; have t := h (i+1) (by simpa using hi); simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using t
  · rintro ⟨h,hs⟩ i hi; cases i with
    | zero => simpa using h
    | succ i => simpa [Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hs i (by simpa using hi)

theorem holds_append {m a xs ys} (hx : Holds m a xs) (hy : Holds m (a+xs.length) ys) : Holds m a (xs++ys) := by
  intro i h; by_cases hi : i < xs.length
  · simpa [List.getElem_append_left hi] using hx i hi
  · have H : i-xs.length < ys.length := by simp only [List.length_append] at h; omega
    have W := hy _ H
    rw [List.getElem_append_right (by omega)]
    convert W using 2 <;> omega

def body : List Op := [.load 94 90,.add 94 94 94,.add 94 94 94,.add 94 94 94,.add 94 94 94,
  .add 94 94 95,.store 91 94,.add 90 90 93,.add 91 91 93,.sub 92 92 93]
def nxt (m : Mem) := body.foldl (fun w op => op.exec w) m
private theorem effect (m : Mem) (hd : 4096 ≤ m 91) (ho : m 93=1) :
    nxt m 90 = m 90+1 ∧ nxt m 91 = m 91+1 ∧ nxt m 92 = m 92-1 ∧
    nxt m 94 = m 95 + 16*m (m 90) ∧ nxt m (m 91) = m 95 + 16*m (m 90) ∧
    (∀ j, j ≠ 90 → j ≠ 91 → j ≠ 92 → j ≠ 94 → j ≠ m 91 → nxt m j = m j) := by
  have h90 : m 91 ≠ 90 := by omega
  have h91 : m 91 ≠ 91 := by omega
  have h92 : m 91 ≠ 92 := by omega
  have h93 : m 91 ≠ 93 := by omega
  have h94 : m 91 ≠ 94 := by omega
  simp [nxt,body,Function.update_apply,ho,Ne.symm h90,Ne.symm h91,Ne.symm h92,Ne.symm h93,Ne.symm h94,h90,h91,h92,h93,h94]
  constructor
  · omega
  · intro j h₁ h₂ h₃ h₄ h₅; simp [h₁,h₂,h₃,h₄,h₅]

def extend := Cmd.whileNZ 92 (linear body)
def tick (h pc : ℕ) := 100 + 3*(h+pc+extend.size+100) + 13*(h+1)*3^body.length
def exitC (h pc : ℕ) := 100 + h + pc + extend.size
private theorem hc {m : Mem} {h pc : ℕ} (hb : Bounded h m) : jc 92 (pc+extend.size) m ≤ exitC h pc := by
  have := logLen_num (m 92); have := logLen_num (pc+extend.size); have := hb 92
  unfold jc exitC; have : logLen 92 ≤ 93 := logLen_num _; omega
private theorem bc {m w : Mem} {h pc : ℕ} (H : 4096 ≤ h) (hb : Bounded h m) (z : w 15=0) :
    jc 92 (pc+extend.size) m + linearCost body m + jc 15 pc w ≤ tick h pc := by
  have a := hc (pc:=pc) hb
  have b := linear_pre_bound body hb (fun p hp x hx => le_trans (show x ≤ 4096 from
    (show ∀ p ∈ body, ∀ x ∈ literals p, x ≤ 4096 by decide) _ hp _ hx) H)
  have e := logLen_num pc; have f := logLen_num 15
  unfold jc at *; rw [z]; have : logLen 0=1 := rfl
  unfold exitC at a; unfold tick; omega


theorem extend_runs (xs : List ℕ) {pc h a d s : ℕ} (m : Mem)
    (hb : Bounded h m) (hz : m 15=0) (ho : m 93=1) (hs : m 90=s) (hd : m 91=a)
    (hk : m 92=xs.length) (hg : m 95=d) (hl : 4096 ≤ s) (hsa : s+xs.length ≤ a)
    (hah : a+xs.length ≤ h) (hx : Holds m s xs) (hv : ∀ x ∈ xs, d+16*x ≤ h) :
    ∃ w, Frame a xs.length m w ∧ Bounded h w ∧ Holds w a (xs.map (fun x => d+16*x)) ∧
    w 91=a+xs.length ∧ (∀ j, j=93 ∨ (95 ≤ j ∧ j ≤ 99) → w j=m j) ∧
      Runs extend pc m w (xs.length*tick h pc+exitC h pc) := by
  induction xs generalizing m a s with
  | nil =>
    refine ⟨m,fun _ _ => rfl,hb,holds_nil m a,by simpa using hd,fun _ _ => rfl,?_⟩
    exact (while_zero (b:=linear body) hk).weaken (by simpa [extend] using hc (pc:=pc) hb)
  | cons x xs ih =>
    have hn : m 92 ≠ 0 := by simp [hk]
    obtain ⟨hhead,htail⟩ := holds_cons.mp hx
    have H : 4096 ≤ m 91 := by simp [hd]; simp only [List.length_cons] at hsa; omega
    obtain ⟨h90,h91,h92,h94,hheap,hrest⟩ := effect m H ho
    rw [hg,hs,hhead] at h94 hheap
    have h95 := hrest 95 (by decide) (by decide) (by decide) (by decide) (by (clear * - hd H h91; omega) )
    have h93 := hrest 93 (by decide) (by decide) (by decide) (by decide) (by (clear * - hd H h91; omega) )
    have h15 := hrest 15 (by decide) (by decide) (by decide) (by decide) (by (clear * - hd H h91; omega) )
    have hxval := hv x List.mem_cons_self
    simp only [List.length_cons] at hk hsa hah
    have b' : Bounded h (nxt m) := by
      intro j; by_cases j90 : j=90; · subst j;omega
      by_cases j91 : j=91; · subst j;omega
      by_cases j92 : j=92; · subst j;omega
      by_cases j94 : j=94; · subst j;omega
      by_cases jdest : j=m 91; · subst j;omega
      rw [hrest j j90 j91 j92 j94 jdest]; exact hb _
    have tail' : Holds (nxt m) (s+1) xs := by
      intro i hi; rw [hrest _ (by (clear * - hs hl h90; omega) ) (by (clear * - hs hl h90; omega) ) (by (clear * - hs hl h90; omega) ) (by (clear * - hs hl h90; omega) ) (by (clear * - hs hd hsa h90 h91 hi; omega) )]; exact htail i hi
    obtain ⟨w,fr,bw,hw,hdone,pres,hr⟩ := ih (m:=nxt m) (a:=a+1) (s:=s+1) b' (h15.trans hz) (h93.trans ho)
      (by (clear * - hs h90; omega) ) (by (clear * - hd h91; omega) ) (by (clear * - hk h92; omega) ) (h95.trans hg) (by (clear * - hs hl h90; omega) ) (by (clear * - hs hd hsa h90 h91; omega) ) (by (clear * - hd hah h91; omega) ) tail'
      (fun y hy => hv y (List.mem_cons_of_mem _ hy))
    refine ⟨w,?_,bw,holds_cons.mpr ⟨?_,hw⟩,by simp only [List.length_cons];omega,?_,?_⟩
    · intro j hj; obtain ⟨hj,hlr⟩ := hj; simp only [List.length_cons] at hlr
      rw [fr _ ⟨hj,by omega⟩]; exact hrest j (by (clear * - hs hd hl hsa h90 h91 hdone hj hlr; omega) ) (by (clear * - hs hd hl hsa h90 h91 hdone hj hlr; omega) ) (by (clear * - hs hd hl hsa h90 h91 hdone hj hlr; omega) ) (by (clear * - hs hd hl hsa h90 h91 hdone hj hlr; omega) ) (by (clear * - hd h91 hdone hlr; omega) )
    · rw [fr a ⟨Or.inr (by (clear * - hd H h91; omega) ),Or.inl (by (clear * - ; omega) )⟩,← hd];exact hheap
    · intro j hj; rw [pres j hj]; exact hrest j (by (clear * - hj; omega) ) (by (clear * - hj; omega) ) (by (clear * - hj; omega) ) (by (clear * - hj; omega) ) (by (clear * - hd H h91 hj; omega) )
    · have hh := while_step (pc:=pc) hn (h15.trans hz) (linear_runs body (pc+1) m) hr
      have hc' := bc (pc:=pc) (w:=nxt m) (by (clear * - hs hd hl hsa hah h90 h91 hdone; omega) ) hb (h15.trans hz)
      apply hh.weaken; unfold extend at hc'; simp only [List.length_cons,Nat.succ_mul]; omega

end TrianglePrep

namespace TrianglePrep
open TriangleRAM TriangleRAM.WordTest MinrankTW

def readStart (d : ℕ) : List Op := [.add 90 96 15,.add 92 97 15,.const 95 d]
def copies : List ℕ → Cmd
  | [] => .skip
  | d::ds => .seq (.seq (linear (readStart d)) extend) (copies ds)
def expand (ds xs : List ℕ) := ds.flatMap (fun d => xs.map (fun x => d+16*x))
@[simp] theorem expand_length (ds xs) : (expand ds xs).length = ds.length*xs.length := by
  induction ds with
  | nil => simp [expand]
  | cons d ds ih => change ((xs.map _)++(expand ds xs)).length = _; simp [ih,Nat.succ_mul,Nat.add_comm]
private theorem starts (d : ℕ) (m : Mem) (z : m 15=0) :
    (readStart d).foldl (fun w op => op.exec w) m =
      Function.update (Function.update (Function.update m 90 (m 96)) 92 (m 97)) 95 d := by
  simp [readStart,z]
def unit (h : ℕ) := tick h h + exitC h h + 13*(h+1)*3^3
private theorem unit_le {pc h n : ℕ} (hp : pc ≤ h) :
    13*(h+1)*3^3 + (n*tick h pc+exitC h pc) ≤ (n+1)*unit h := by
  have ht : tick h pc ≤ tick h h := by unfold tick;omega
  have he : exitC h pc ≤ exitC h h := by unfold exitC;omega
  have hn := Nat.mul_le_mul_left n (ht.trans (show tick h h ≤ unit h by unfold unit;omega))
  rw [Nat.add_mul,one_mul]; have hrem : 13*(h+1)*3^3 + exitC h pc ≤ unit h := by unfold unit;omega
  omega

theorem holds_congr {m w : Mem} {s : ℕ} {xs : List ℕ} (he : ∀ j, s ≤ j → j < s+xs.length → w j=m j)
    (hx : Holds m s xs) : Holds w s xs := by intro i hi;rw [he _ (by omega) (by omega)];exact hx _ hi


theorem copies_runs (ds xs : List ℕ) {pc h a s : ℕ} (m : Mem)
    (hb : Bounded h m) (hz : m 15=0) (ho : m 93=1) (hs : m 96=s) (hk : m 97=xs.length)
    (hd : m 91=a) (hl : 4096 ≤ s) (hsa : s+xs.length ≤ a) (hah : a+ds.length*xs.length ≤ h)
    (hpc : pc+(copies ds).size ≤ h) (hx : Holds m s xs) (hds : ∀ d ∈ ds, d ≤ 8)
    (hv : ∀ d ∈ ds, ∀ x ∈ xs, d+16*x ≤ h) :
    ∃ w, Frame a (ds.length*xs.length) m w ∧ Bounded h w ∧ Holds w a (expand ds xs) ∧
      w 91=a+ds.length*xs.length ∧ (∀ j, j=93 ∨ (96 ≤ j ∧ j ≤ 99) → w j=m j) ∧
      Runs (copies ds) pc m w (ds.length*((xs.length+1)*unit h)) := by
  induction ds generalizing a pc m with
  | nil => exact ⟨m,fun _ _ => rfl,hb,holds_nil m a,by simpa using hd,fun _ _=>rfl,by simpa [copies] using skip_runs pc m⟩
  | cons d ds ih =>
    let pre := linear (readStart d)
    let part := Cmd.seq pre extend
    let m₁ := Function.update (Function.update (Function.update m 90 (m 96)) 92 (m 97)) 95 d
    have Hd := hds d List.mem_cons_self
    have H : 4096 ≤ h := by omega
    have hz₁ : m₁ 15=0 := by simpa [m₁] using hz
    have ho₁ : m₁ 93=1 := by simpa [m₁] using ho
    have ha₁ : m₁ 91=a := by simpa [m₁] using hd
    have hs₁ : m₁ 90=s := by simpa [m₁] using hs
    have hk₁ : m₁ 92=xs.length := by simpa [m₁] using hk
    have hd₁ : m₁ 95=d := by simp [m₁]
    have fr₁ : ∀ j, j≠90 → j≠92 → j≠95 → m₁ j=m j := by intro j hj hk hl;simp [m₁,Function.update_apply,hj,hk,hl]
    have hb₁ : Bounded h m₁ := by
      intro j;by_cases hj : j=90; · subst j; simp [m₁];exact hb _
      by_cases hj' : j=92; · subst j; simp [m₁];exact hb _
      by_cases hj'' : j=95; · subst j;omega
      rw [fr₁ _ hj hj' hj''];exact hb _
    have hx₁ : Holds m₁ s xs := holds_congr (fun j h₁ _ => fr₁ _ (heap_hi (hl.trans h₁) (by decide)) (heap_hi (hl.trans h₁) (by decide)) (heap_hi (hl.trans h₁) (by decide))) hx
    simp only [List.length_cons,Nat.succ_mul] at hah
    obtain ⟨w,fw,bw,hw,ha,pw,rw₁⟩ := extend_runs xs (pc:=pc+pre.size) m₁ hb₁ hz₁ ho₁ hs₁ ha₁ hk₁ hd₁ hl hsa (by (clear * - ha₁ hk₁ hah; omega) ) hx₁
      (hv d List.mem_cons_self)
    have frw : ∀ j, Safe a xs.length j → w j=m j := by
      intro j hj;rw [fw j hj];exact fr₁ _ (outside_reg hj.1 (by decide) (by decide)) (outside_reg hj.1 (by decide) (by decide)) (outside_reg hj.1 (by decide) (by decide))
    have pw' : ∀ j, j=93 ∨ (96 ≤ j ∧ j ≤ 99) → w j=m j := by
      intro j hj;rw [pw j (by (clear * - hj; omega) )];exact fr₁ _ (by (clear * - hj; omega) ) (by (clear * - hj; omega) ) (by (clear * - hj; omega) )
    have zw := frw 15 ⟨Or.inl (by decide),Or.inl (by (clear * - hl hs hd hsa ha₁ hs₁ hk₁ ha; omega) )⟩
    have xw : Holds w s xs := holds_congr (fun j h₁ h₂ => frw _ ⟨Or.inr (by (clear * - hl hs hs₁ h₁; omega) ),Or.inl (by (clear * - hs hsa ha₁ hs₁ hk₁ ha h₂; omega) )⟩) hx
    have offs : pc+part.size+(copies ds).size ≤ h := by simpa [copies,part,pre,Cmd.size,Nat.add_assoc] using hpc
    obtain ⟨u,fu,bu,hu,ua,pu,ru⟩ := ih (a:=a+xs.length) (pc:=pc+part.size) w bw (zw.trans hz)
      ((pw' 93 (by decide)).trans ho) ((pw' 96 (by decide)).trans hs) ((pw' 97 (by decide)).trans hk) ha (by (clear * - hs hk hsa ha₁ hs₁ hk₁ ha; omega) ) (by (clear * - ha₁ hk₁ hah ha; omega) ) offs xw
      (fun e he=>hds e (List.mem_cons_of_mem _ he)) (fun e he=>hv e (List.mem_cons_of_mem _ he))
    have fh : Holds u a (xs.map (fun x=>d+16*x)) := holds_congr (fun j h₁ h₂=> fu _ ⟨Or.inr (by (clear * - hl hs hsa ha₁ hs₁ hk₁ ha h₁; omega) ), Or.inl (by simpa using h₂)⟩) hw
    refine ⟨u,?_,bu,holds_append (ys:=expand ds xs) fh (by simpa only [List.length_map] using hu),?_,fun j hj=>(pu j hj).trans (pw' j hj),?_⟩
    · intro j hj;obtain ⟨hr,hi⟩ := hj;simp only [List.length_cons,Nat.succ_mul] at hi
      rw [fu _ ⟨hr,by omega⟩,frw _ ⟨hr,by omega⟩]
    · simp only [List.length_cons,Nat.succ_mul];omega
    · have ru₁ := linear_runs (readStart d) pc m
      rw [starts d m hz] at ru₁
      have hh := seq_runs (seq_runs ru₁ rw₁) ru
      apply hh.weaken
      have cb := linear_pre_bound (readStart d) hb (by intro p hp x hx;simp [readStart] at hp;rcases hp with rfl|rfl|rfl <;> simp [literals] at hx <;> omega)
      have cp : pc+pre.size ≤ h := by unfold part at offs;simp only [Cmd.size] at offs;omega
      have c := unit_le (n:=xs.length) cp
      change linearCost (readStart d) m ≤ 13*(h+1)*3^3 at cb
      rw [List.length_cons,Nat.succ_mul ds.length]; omega

end TrianglePrep

namespace TrianglePrep
open TriangleRAM TriangleRAM.WordTest MinrankTW

def digits : List ℕ := [0,1,2,3,4,5,6,7,8]
def words : ℕ → List ℕ | 0 => [0] | k+1 => expand digits (words k)
@[simp] theorem length_words (k : ℕ) : (words k).length = 9^k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [words,ih,digits,pow_succ,Nat.mul_comm]
private theorem small_words {x k : ℕ} (hx : x ∈ words k) : x < 16^k := by
  induction k generalizing x with
  | zero => simp [words] at hx;omega
  | succ k ih =>
    obtain ⟨d,hd,hw⟩ := List.mem_flatMap.mp hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    have hl := ih hv;have : d≤8 := (show ∀ d ∈ digits, d≤8 by decide) d hd
    rw [pow_succ];omega

def bump : List Op := [.add 96 96 97,.sub 97 91 96,.sub 98 98 93]
def round := Cmd.seq (copies digits) (linear bump)
def layers := Cmd.whileNZ 98 round
def roundBudget (h N : ℕ) := 9*((N+1)*unit h) + 13*(h+1)*3^3 + 10*(h+101)
private theorem jb {h i p : ℕ} {w : Mem} (hb : Bounded h w) (hi : i≤99) (hp : p≤h) : jc i p w ≤ 3*(h+101) := by
  have := hb i;have := logLen_num i;have := logLen_num p;have := logLen_num (w i);unfold jc;omega

end TrianglePrep

namespace TrianglePrep
open TriangleRAM TriangleRAM.WordTest MinrankTW

def boot : List Op := [.const 93 1,.const 97 1,.add 91 96 93,.store 96 15]
def generate := Cmd.seq (linear boot) layers


end TrianglePrep

namespace TrianglePrep
private theorem width_bounds {k n : ℕ} (hw : k ≤ (n+2).size) :
    let X := 2*(n+2); k≤X ∧ 9^k≤X^4 ∧ 16^k≤X^4 := by
  dsimp only
  have hs : 0<(n+2).size := Nat.size_pos.mpr (by omega)
  have a := Nat.lt_size.mp (show (n+2).size-1 < (n+2).size by omega)
  have p : 2^k ≤ 2*(n+2) := calc
    _ ≤ 2^(n+2).size := Nat.pow_le_pow_right (by decide) hw
    _ = 2^((n+2).size-1)*2 := by rw [← Nat.pow_succ];congr 1;omega
    _ ≤ _ := by omega
  have q : 16^k ≤ (2*(n+2))^4 := calc
    _ = (2^k)^4 := by change (2^4)^k = _;rw [← pow_mul,← pow_mul,Nat.mul_comm]
    _ ≤ _ := Nat.pow_le_pow_left p _
  exact ⟨(Nat.le_of_lt Nat.lt_two_pow_self).trans p,(Nat.pow_le_pow_left (by decide : 9≤16) _).trans q,q⟩

end TrianglePrep

namespace TrianglePrep

theorem words_eq_candidates (k : ℕ) : words k = TriangleCover.Words.candidateWords k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [words,expand,TriangleCover.Words.candidateWords,ih];rfl
end TrianglePrep

namespace TrianglePrep.RowScan
open TriangleRAM TriangleRAM.WordTest TriangleCover.Words MinrankTW

def predicate (p _ : ℕ) := validDigit p
private theorem valid_pred (k p s : ℕ) : digitPredicate predicate k p s = validWord k p := by
  induction k generalizing p s with | zero => rfl | succ k ih => simp [digitPredicate,predicate,validWord,ih]
def prep : List Op := [.add 32 98 15,.add 33 90 15,.const 34 0,.const 35 1,.const 36 1]
def bump : List Op := [.const 35 1,.store 91 90,.add 91 91 36,.add 90 90 35,.sub 99 99 35]
def body := (linear prep).seq (loop.seq (linear bump))
def scan := Cmd.whileNZ 99 body
private def micro (l : List Op) (m : Mem) := l.foldl (fun w op=>op.exec w) m
def cb (pc h k : ℕ) := 13*(h+1)*(3^5+3^5) + k*iterBound h (pc+5)+exitBound h (pc+5)
theorem body_runs (pc h : ℕ) (m : Mem) (hb : Bounded h m) (z : m 15 = 0) (ht : Table predicate m)
    (base : m 41 = 1024) (lo : 4096 ≤ m 91) (hi : m 91 < h) (ctr : m 90 < h) :
    ∃ w, Bounded h w ∧ Effect m w (validWord (m 98) (m 90)) ∧ Runs body pc m w (cb pc h (m 98)) := by
  let v := micro prep m
  have fr : ∀ i, i < 32 ∨ i > 36 → v i = m i := by 
    intro i hi
    have hn {x : ℕ} (lo : 32 ≤ x) (hu : x ≤ 36) : i ≠ x := by clear * - lo hu hi; omega
    simp [v,micro,prep,Function.update_apply,hn (by decide : 32≤32) (by decide : 32≤36),hn (by decide : 32≤33) (by decide : 33≤36),hn (by decide : 32≤34) (by decide : 34≤36),hn (by decide : 32≤35) (by decide : 35≤36),hn (by decide : 32≤36) (by decide : 36≤36)]
  have ef : v 32 = m 98 ∧ v 33 = m 90 ∧ v 34 = 0 ∧ v 35 = 1 ∧ v 36 = 1 := by simp [v,micro,prep,z]
  obtain ⟨v32,v33,v34,v35,v36⟩ := ef
  have bv : Bounded h v := by
    intro i;by_cases hh : i < 32 ∨ i > 36; · rw [fr i hh];exact hb _
    push_neg at hh; obtain ⟨_,_⟩ := hh;interval_cases i <;> simp only [v32,v33,v34,v35,v36] <;> first | exact hb _ | omega
  obtain ⟨u,fu,bu,uh,ur⟩ := run_word_loop predicate (pc:=pc+5) (by (clear * - lo hi; omega) ) (m 98) v true bv v32
    ((fr _ (by decide)).trans z) v35 v36 ((fr _ (by decide)).trans base) (fun a ha b hb => (fr _ (Or.inr (by (clear * - ha hb; omega) ))).trans (ht a ha b hb))
  rw [Bool.true_and,valid_pred,v33] at uh
  have keep (i : ℕ) (hh : i < 32 ∨ 40 < i) : u i = m i := (fu _ hh).trans (fr _ (by (clear * - hh; omega) ))
  let w := micro bump u
  have fbu : ∀ i, i ≠ 90 → i ≠ 91 → i ≠ 99 → i ≠ 35 → i ≠ u 91 → w i = u i := by
    intro i h₁ h₂ h₃ h₄ h₅;simp [w,micro,bump,Function.update_apply,h₁,h₂,h₃,h₄,h₅]
  have u90 := keep 90 (by decide); have u91 := keep 91 (by decide);have u99 := keep 99 (by decide)
  have L : 4096 ≤ u 91 := by omega
  have E : w 90 = u 90+1 ∧ w 91 = u 91+u 36 ∧ w 99 = u 99-1 ∧ w (u 91)=u 90 := by
    have t₁ : u 91 ≠ 90 := by omega
    have t₂ : u 91 ≠ 91 := by omega
    have t₃ : u 91 ≠ 99 := by omega
    have t₄ : 36 ≠ u 91 := by omega
    have t₅ : 35 ≠ u 91 := by omega
    simp [w,micro,bump,Function.update_apply,t₁,t₂,t₃,t₄,t₅,Ne.symm t₁,Ne.symm t₂,Ne.symm t₃]
  obtain ⟨w90,w91,w99,wh⟩ := E
  have bound : Bounded h w := by
    intro i;by_cases i90 : i = 90; · subst i;omega
    by_cases i91 : i = 91; · subst i;have := Bool.toNat_le (validWord (m 98) (m 90));omega
    by_cases i99 : i = 99; · subst i;have := hb 99;omega
    by_cases iu : i = u 91; · subst i;omega
    by_cases i35 : i = 35; · subst i;simp [w,micro,bump,Function.update_apply,iu];omega
    rw [fbu _ i90 i91 i99 i35 iu];exact bu i
  refine ⟨w,bound,⟨by omega,by omega,by omega,by simpa [u91,u90] using wh,?_⟩,?_⟩
  · intro i hh A B C D;rw [fbu _ A B C (by (clear * - lo u91 hh A B C D; omega) ) (by (clear * - u91 D; omega) )];exact keep i hh
  · have pp := linear_pre_bound prep hb (fun p hp x hx=>((show ∀ p ∈ prep, ∀ x ∈ literals p,x ≤ 100 by decide) _ hp _ hx).trans (by (clear * - lo hi u91; omega) ))
    have pb := linear_pre_bound bump bu (fun p hp x hx=>((show ∀ p ∈ bump, ∀ x ∈ literals p,x ≤ 100 by decide) _ hp _ hx).trans (by (clear * - lo hi u91; omega) ))
    change linearCost prep m ≤ 13*(h+1)*3^5 at pp;change linearCost bump u ≤ 13*(h+1)*3^5 at pb
    apply (seq_runs (linear_runs prep pc m) (seq_runs ur (linear_runs bump (pc+5+loop.size) u))).weaken
    unfold cb; clear * - pp pb; omega
end TrianglePrep.RowScan

namespace TrianglePrep.RowScan
open TriangleRAM TriangleRAM.WordTest TriangleCover.Words MinrankTW

def array (m : Mem) (a : ℕ) : List ℕ → Prop | [] => True | p::ps => m a = p ∧ array m (a+1) ps

def rowsFrom (k : ℕ) : ℕ → ℕ → List ℕ
  | x,0 => []
  | x,r+1 => let rest := rowsFrom k (x+1) r; if validWord k x then x::rest else rest

theorem rowsFrom_eq (k x r : ℕ) : rowsFrom k x r = (List.range' x r).filter (validWord k) := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih => simp only [rowsFrom,List.range'_succ,List.filter_cons,ih]

private def jump (r addr h : ℕ) := 1+logLen r+logLen addr+(h+1)
private theorem jbound (r addr : ℕ) {h : ℕ} {m : Mem} (hb : Bounded h m) : jc r addr m ≤ jump r addr h := by
  have := hb r;have := logLen_num (m r); unfold jc jump;omega

def budget (pc h k r : ℕ) := r*(jump 99 (pc+scan.size) h+cb (pc+1) h k+jump 15 pc h)+jump 99 (pc+scan.size) h

theorem scan_runs (k x r : ℕ) {pc h a : ℕ} (m : Mem) (hb : Bounded h m) (z : m 15 = 0) (ht : Table predicate m)
    (base : m 41 = 1024) (lo : 4096 ≤ a) (ha : m 91 = a) (hx : m 90 = x) (hr : m 99 = r) (hk : m 98 = k)
    (H₁ : a+r ≤ h) (H₂ : x+r ≤ h) :
    ∃ w, Bounded h w ∧ w 91 = a+(rowsFrom k x r).length ∧ w 90 = x+r ∧ w 99 = 0 ∧ array w a (rowsFrom k x r) ∧
      (∀ i, (i < 32 ∨ 40 < i) → i ≠ 90 → i ≠ 91 → i ≠ 99 → (i < a ∨ a+r ≤ i) → w i = m i) ∧
      Runs scan pc m w (budget pc h k r) := by
  induction r generalizing x a m with
  | zero => refine ⟨m,hb,by simpa [rowsFrom] using ha,by simpa using hx,hr,trivial,fun _ _ _ _ _ _=>rfl,?_⟩
            simpa [scan,budget] using (while_zero (pc:=pc) (b:=body) hr).weaken (jbound 99 (pc+scan.size) hb)
  | succ r ih =>
    obtain ⟨v,bv,E,rv⟩ := body_runs (pc+1) h m hb z ht base (by (clear * - lo ha; omega) ) (by (clear * - ha H₁; omega) ) (by (clear * - hx H₂; omega) )
    rw [hk,hx] at E;rw [hk] at rv
    let b := validWord k x
    have b1 : b.toNat ≤ 1 := Bool.toNat_le _
    have ea : v 91 = a+b.toNat := by rw [E.dest,ha]
    have ex : v 90 = x+1 := by rw [E.next,hx]
    have er : v 99 = r := by rw [E.count,hr];omega
    have restore (i : ℕ) (hh : i < 32 ∨ 40 < i) (i₁ : i ≠ 90) (i₂ : i ≠ 91) (i₃ : i ≠ 99) (HH : i < 4096) : v i = m i := E.keep _ hh i₁ i₂ i₃ (by (clear * - lo ha ea HH; omega) )
    have vz := (restore 15 (by decide) (by decide) (by decide) (by decide) (by decide)).trans z
    have vk := (restore 98 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hk
    have vb := (restore 41 (by decide) (by decide) (by decide) (by decide) (by decide)).trans base
    have vt : Table predicate v := fun c hc d hd => (restore _ (Or.inr (by (clear * - hc hd; omega) )) (by (clear * - hc hd; omega) ) (by (clear * - hc hd; omega) ) (by (clear * - hc hd; omega) ) (by (clear * - hc hd; omega) )).trans (ht c hc d hd)
    obtain ⟨w,bw,wa,wx,wr,wo,wf,run⟩ := ih (x:=x+1) (a:=a+b.toNat) v bv vz vt vb (by (clear * - lo ha b1 ea; omega) ) ea ex er vk (by (clear * - ha H₁ b1 ea er; omega) ) (by (clear * - H₂ ex er; omega) )
    refine ⟨w,bw,?_,by omega,wr,?_,?_,?_⟩
    · cases hd : validWord k x <;> simpa [rowsFrom,b,hd,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using wa
    · cases hd : validWord k x with
      | false => simpa [rowsFrom,b,hd] using wo
      | true =>
        rw [rowsFrom,if_pos hd];refine ⟨?_,by simpa [b,hd] using wo⟩
        rw [wf a (Or.inr (by (clear * - lo ha ea wa; omega) )) (by (clear * - lo ha ea wa; omega) ) (by (clear * - lo ha ea wa; omega) ) (by (clear * - lo ha ea wa; omega) ) (Or.inl (by simp [b,hd])),← ha,E.head,hx]
    · intro i hh i₁ i₂ i₃ hinterval;rw [wf i hh i₁ i₂ i₃ (by (clear * - ha b1 ea er wa hinterval; omega) ),E.keep _ hh i₁ i₂ i₃ (by (clear * - ha ea er wa hinterval; omega) )]
    · apply (while_step (pc:=pc) (b:=body) (r:=99) (show m 99 ≠ 0 by omega) vz rv run).weaken
      have f := jbound 99 (pc+scan.size) hb;have g := jbound 15 pc bv
      change jc 99 (pc+scan.size) m + cb (pc+1) h k + jc 15 pc v + budget pc h k r ≤ budget pc h k (r+1)
      simp only [budget,Nat.succ_mul];omega


theorem rowsFrom_initial (k : ℕ) : rowsFrom k 0 (64^k) = initialRows k := by simp [rowsFrom_eq,initialRows,List.range_eq_range']
end TrianglePrep.RowScan

namespace TrianglePrep.RowScan
open TriangleRAM TriangleRAM.WordTest MinrankTW

def powStep : List Op := [.add 99 99 99,.add 99 99 99,.add 99 99 99,.add 99 99 99,.add 99 99 99,.add 99 99 99,.sub 95 95 93]
def power := Cmd.whileNZ 95 (linear powStep)
private def powC (pc h : ℕ) := jump 95 (pc+power.size) h+13*(h+1)*3^7+jump 15 pc h

theorem power_runs (r t pc h : ℕ) (m : Mem) (hb : Bounded h m) (z : m 15=0) (one : m 93=1)
    (hr : m 95=r) (ht : m 99=t) (hl : 4096≤h) (hc : t*64^r≤h) :
    ∃ w, Bounded h w ∧ w 99=t*64^r ∧ w 95=0 ∧ (∀ i, i≠95 → i≠99 → w i=m i) ∧
      Runs power pc m w (r*powC pc h+jump 95 (pc+power.size) h) := by
  induction r generalizing t m with
  | zero => refine ⟨m,hb,by simpa using ht,hr,fun _ _ _=>rfl,?_⟩
            simpa [power] using (while_zero (pc:=pc) (b:=linear powStep) hr).weaken (jbound 95 (pc+power.size) hb)
  | succ r ih =>
    let v := powStep.foldl (fun w op=>op.exec w) m
    have ef : v 99=64*t ∧ v 95=r ∧ ∀ i, i≠95 → i≠99 → v i=m i := by
      simp [v,powStep,Function.update_apply,ht,hr,one];constructor
      · omega
      · intro i A B;simp [A,B]
    obtain ⟨v99,v95,vf⟩ := ef
    have hpt : 64*t*64^r=t*64^(r+1) := by ring
    have pos : 0<64^r := pow_pos (by decide) _
    have hsmall : 64*t ≤ h := (Nat.le_mul_of_pos_right _ pos).trans (hpt ▸ hc)
    have bv : Bounded h v := by
      intro i;by_cases A : i=99; · subst i;omega
      by_cases B : i=95; · subst i;have := hb 95;omega
      rw [vf _ B A];exact hb _
    have vz := (vf 15 (by decide) (by decide)).trans z
    obtain ⟨w,bw,w99,w95,fw,rw₁⟩ := ih (64*t) v bv vz ((vf _ (by decide) (by decide)).trans one) v95 v99 (hpt ▸ hc)
    refine ⟨w,bw,w99.trans hpt,w95,fun i A B=>(fw i A B).trans (vf i A B),?_⟩
    apply (while_step (pc:=pc) (b:=linear powStep) (r:=95) (show m 95≠0 by omega) vz (linear_runs powStep (pc+1) m) rw₁).weaken
    have c := linear_pre_bound powStep hb (fun p hp x hx=>((show ∀ p ∈ powStep, ∀ x ∈ literals p,x≤99 by decide) _ hp _ hx).trans (by (clear * - hl; omega) ))
    change linearCost powStep m ≤ 13*(h+1)*3^7 at c
    have a := jbound 95 (pc+power.size) hb;have b := jbound 15 pc bv
    change jc 95 (pc+power.size) m + linearCost powStep m + jc 15 pc v + (r*powC pc h + _) ≤ _
    rw [Nat.succ_mul r];unfold powC;omega
end TrianglePrep.RowScan

namespace TrianglePrep.RowScan
open TriangleRAM TriangleRAM.WordTest TriangleCover.Words MinrankTW

def startOps : List Op := [.const 41 1024,.const 90 0,.add 91 96 15,.const 93 1,.add 95 98 15,.const 99 1]
def install := linear (initOps predicate 1024)
def generator := install.seq ((linear startOps).seq (power.seq scan))
def generatorCost (pc h k : ℕ) := let p := pc+install.size+(linear startOps).size
  13*(h+1)*3^1024+(13*(h+1)*3^6+(k*powC p h+jump 95 (p+power.size) h+budget (p+power.size) h k (64^k)))



theorem generate_rows (pc h k b : ℕ) (m : Mem) (hm : Bounded h m) (z : m 15 = 0) (hk : m 98 = k) (hb : m 96 = b)
    (hl : 4096 ≤ b) (he : b+64^k ≤ h) :
    ∃ w, Bounded h w ∧ w 91 = b+(initialRows k).length ∧ array w b (initialRows k) ∧
      (∀ i, (i < 32 ∨ 41 < i) → (i < 90 ∨ 99 < i) → (i < 1024 ∨ 2048 ≤ i) → (i < b ∨ b+64^k ≤ i) → w i = m i) ∧
      Runs generator pc m w (generatorCost pc h k) := by
  have b_le_h : b ≤ h := (Nat.le_add_right b _).trans he
  have hwide : 4096 ≤ h := hl.trans b_le_h
  let v := loaded predicate 1024 m
  obtain ⟨tv,bv,_,rv⟩ := run_install predicate pc (h:=h) (by omega) m hm
  have vf (i) (hi : i < 1024 ∨ 2048 ≤ i) : v i = m i := by simp [v,loaded];omega
  let u := micro startOps v
  have uf (i) (h₁ : i ≠ 41) (h₂ : i ≠ 90) (h₃ : i ≠ 91) (h₄ : i ≠ 93) (h₅ : i ≠ 95) (h₆ : i ≠ 99) : u i = v i := by
    simp [u,micro,startOps,Function.update_apply,h₁,h₂,h₃,h₄,h₅,h₆]
  have vz := (vf 15 (by decide)).trans z;have vk := (vf 98 (by decide)).trans hk;have vb := (vf 96 (by decide)).trans hb
  have us : u 41 = 1024 ∧ u 90 = 0 ∧ u 91 = b ∧ u 93 = 1 ∧ u 95 = k ∧ u 99 = 1 := by simp [u,micro,startOps,vz,vk,vb]
  obtain ⟨u41,u90,u91,u93,u95,u99⟩ := us
  have bu : Bounded h u := by
    intro i;by_cases A : i = 41; · subst i;omega
    by_cases B : i = 90; · subst i;omega
    by_cases C : i = 91; · subst i;omega
    by_cases D : i = 93; · subst i;omega
    by_cases E : i = 95; · subst i;have := hm 98;omega
    by_cases F : i = 99; · subst i;omega
    rw [uf _ A B C D E F];exact bv _
  let p := pc+install.size+(linear startOps).size
  have uz := (uf 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans vz
  obtain ⟨q,bq,q99,q95,qf,rq⟩ := power_runs k 1 p h u bu uz u93 u95 u99 (by (clear * - hwide; omega) ) (by simpa using (show 64^k ≤ h by omega))
  have qz := (qf 15 (by decide) (by decide)).trans uz
  have qk := (qf 98 (by decide) (by decide)).trans ((uf 98 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans vk)
  have tq : Table predicate q := by
    intro a ha d hd
    have big : 100 ≤ 1024+16*a+d := by omega
    have ne {j : ℕ} (hj : j < 100) : 1024+16*a+d ≠ j := (hj.trans_le big).ne.symm
    exact (qf _ (ne (by decide)) (ne (by decide))).trans <| (uf _ (ne (by decide)) (ne (by decide)) (ne (by decide)) (ne (by decide)) (ne (by decide)) (ne (by decide))).trans (tv _ ha _ hd)
  obtain ⟨w,bw,w91,_,_,arr,fw,wr⟩ := scan_runs k 0 (64^k) (pc:=p+power.size) q bq qz tq
    ((qf _ (by decide) (by decide)).trans u41) hl ((qf _ (by decide) (by decide)).trans u91) ((qf _ (by decide) (by decide)).trans u90)
    (by simpa using q99) qk he (by (clear * - hl he vb u91 q99; omega) )
  rw [rowsFrom_initial] at w91 arr
  refine ⟨w,bw,w91,arr,?_,?_⟩
  · intro i H₁ H₂ H₃ H₄
    have not32 {j : ℕ} (lo : 32 ≤ j) (hi : j ≤ 41) := outside_reg H₁ lo hi
    have not90 {j : ℕ} (lo : 90 ≤ j) (hi : j ≤ 99) := outside_reg H₂ lo hi
    exact (fw _ (H₁.imp_right (fun h => (by decide : 40 ≤ 41).trans_lt h)) (not90 (by decide) (by decide)) (not90 (by decide) (by decide)) (not90 (by decide) (by decide)) H₄).trans <|
      (qf _ (not90 (by decide) (by decide)) (not90 (by decide) (by decide))).trans <|
      (uf _ (not32 (by decide) (by decide)) (not90 (by decide) (by decide)) (not90 (by decide) (by decide)) (not90 (by decide) (by decide)) (not90 (by decide) (by decide)) (not90 (by decide) (by decide))).trans (vf i H₃)
  · have hc := linear_pre_bound startOps bv (fun op hp x hx=>((show ∀ op ∈ startOps, ∀ x ∈ literals op,x ≤ 1024 by decide) _ hp _ hx).trans (by (clear * - hwide; omega) ))
    exact seq_runs rv (seq_runs ((linear_runs startOps (pc+install.size) v).weaken hc) (seq_runs rq wr))
end TrianglePrep.RowScan

namespace TrianglePrep

theorem row_power_bound {k n : ℕ} (hk : k ≤ (n+2).size) : 64^k ≤ (2*(n+2))^8 := by
  obtain ⟨_,_,h⟩ := width_bounds hk
  calc
    _ ≤ (16^2)^k := Nat.pow_le_pow_left (by decide) _
    _ = (16^k)^2 := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
    _ ≤ ((2*(n+2))^4)^2 := Nat.pow_le_pow_left h _
    _ = _ := by ring
end TrianglePrep


namespace TrianglePrep
open TriangleRAM TriangleRAM.WordTest MinrankTW
set_option maxRecDepth 4000 in


theorem layers_bounds_runs (r j N : ℕ) {pc h s : ℕ} (m : Mem) (hb : Bounded h m) (hz : m 15=0)
    (ho : m 93=1) (hs : m 96=s) (hl : m 97=9^j) (hr : m 98=r) (ha : m 91=s+9^j)
    (hslo : 4096 ≤ s) (hx : Holds m s (words j)) (hN : 9^(j+r) ≤ N)
    (hval : 16^(j+r) ≤ h) (hheap : s+9^j+r*N ≤ h) (hpc : pc+layers.size ≤ h) :
    ∃ w, s ≤ w 96 ∧ w 91 ≤ s+9^j+r*N ∧ Bounded h w ∧ Frame (s+9^j) (r*N) m w ∧
      Holds w (w 96) (words (j+r)) ∧ w 97=9^(j+r) ∧ w 91=w 96+9^(j+r) ∧ w 98=0 ∧
      Runs layers pc m w (r*roundBudget h N + 3*(h+101)) := by
  induction r generalizing j s m with
  | zero =>
    refine ⟨m,by omega,by omega,hb,fun _ _=>rfl,by simpa [hs] using hx,by simpa using hl,by simpa [hs] using ha,hr,?_⟩
    exact (while_zero (b:=round) hr).weaken (by simpa [layers] using jb hb (by decide : 98≤99) hpc)
  | succ r ih =>
    let a := s+9^j
    let R := 9^(j+1)
    have ht : 9^j ≤ N := (Nat.pow_le_pow_right (by decide) (by (clear * - ; omega)  : j ≤ j+(r+1))).trans hN
    have hR : R ≤ N := (Nat.pow_le_pow_right (by decide) (by (clear * - ; omega)  : j+1 ≤ j+(r+1))).trans hN
    have hbase : a+R+r*N ≤ h := by dsimp [a];rw [Nat.succ_mul] at hheap;omega
    have hwords : ∀ d ∈ digits, ∀ v ∈ words j, d+16*v ≤ h := by
      intro d hd v hv;have hd8 := (show ∀ d ∈ digits, d≤8 by decide) d hd; have hsmall := small_words hv
      have hh := (Nat.pow_le_pow_right (by decide : 0<16) (by (clear * - ; omega)  : j+1 ≤ j+(r+1))).trans hval
      rw [pow_succ] at hh;omega
    have hshape : (pc+1)+(copies digits).size+(linear bump).size+1 = pc+layers.size := loop_shape ..
    have hsize : digits.length*(words j).length = R := by rw [length_words];change 9*9^j=9^(j+1);rw [pow_succ,Nat.mul_comm]
    obtain ⟨w,fw,bw,hw,wa,wp,wr⟩ := copies_runs digits (words j) (pc:=pc+1) (a:=a) m hb hz ho hs
      (by simpa using hl) ha hslo (by simp [a]) (by rw [hsize];omega) (by (clear * - hpc hshape; omega) ) hx (by decide) hwords
    rw [hsize] at fw wa
    let u := bump.foldl (fun w op=>op.exec w) w
    have uw : u 96 = w 96+w 97 ∧ u 97=w 91-(w 96+w 97) ∧ u 98=w 98-w 93 ∧
        ∀ i, i≠96 → i≠97 → i≠98 → u i=w i := by
      simp [u,bump,Function.update_apply];intro i h₁ h₂ h₃;simp [h₁,h₂,h₃]
    obtain ⟨u96,u97,u98,uf⟩ := uw
    have w96 := (wp 96 (by decide)).trans hs;have w97 := (wp 97 (by decide)).trans hl
    have w98 := (wp 98 (by decide)).trans hr;have w93 := (wp 93 (by decide)).trans ho
    have t96 : u 96=a := by rw [u96,w96,w97]
    have t97 : u 97=R := by rw [u97,wa,w96,w97];simp [a]
    have t98 : u 98=r := by omega
    have ub : Bounded h u := by
      intro i;by_cases he : i=96; · subst i; rw [t96]; exact (Nat.le_add_right a _).trans ((Nat.le_add_right _ _).trans hbase)
      by_cases hf : i=97; · subst i; rw [t97]; exact (Nat.le_add_left R a).trans ((Nat.le_add_right _ _).trans hbase)
      by_cases hg : i=98; · subst i; rw [t98]; exact (Nat.le_succ r).trans (by simpa only [hr] using hb 98)
      rw [uf _ he hf hg];exact bw _
    have u15 := (uf 15 (by decide) (by decide) (by decide)).trans ((fw 15 ⟨Or.inl (by decide),Or.inl (by dsimp [a];omega)⟩).trans hz)
    have u91 := (uf 91 (by decide) (by decide) (by decide)).trans wa
    have u93 := (uf 93 (by decide) (by decide) (by decide)).trans w93
    have habig : 4096 ≤ a := hslo.trans (Nat.le_add_right s _)
    have uwords : Holds u a (words (j+1)) := holds_congr (fun i hi _ => uf _ (heap_hi (habig.trans hi) (by decide)) (heap_hi (habig.trans hi) (by decide)) (heap_hi (habig.trans hi) (by decide))) hw
    obtain ⟨v,ilow,ihigh,bv,fv,hv,v97,v91,v98,rv⟩ := ih (j:=j+1) (s:=a) u ub u15 u93 t96 t97 t98 u91
      habig uwords (by simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hN)
      (by simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hval) hbase
    have ej : j+(r+1) = j+1+r := by omega
    have hlast := ihigh
    rw [show 9^(j+1)=R from rfl] at hlast
    refine ⟨v,by dsimp [a] at ilow; omega,by rw [Nat.succ_mul];dsimp [a] at hlast;omega,bv,?_,ej ▸ hv,ej ▸ v97,ej ▸ v91,v98,?_⟩
    · intro i hi; obtain ⟨hreg,hi⟩ := hi;change i<a ∨ a+(r+1)*N ≤ i at hi
      have ⟨later,now⟩ := next_ranges hR hi
      rw [fv i ⟨hreg,later⟩, uf i (outside_reg hreg (by decide) (by decide)) (outside_reg hreg (by decide) (by decide)) (outside_reg hreg (by decide) (by decide)),fw i ⟨hreg,now⟩]
    · have rr := seq_runs wr (linear_runs bump ((pc+1)+(copies digits).size) w)
      have hh := while_step (b:=round) (pc:=pc) (show m 98≠0 by omega) u15 rr rv
      apply hh.weaken;rw [Nat.succ_mul r];have c₁ := jb hb (by decide : 98≤99) hpc
      have c₂ := jb ub (by decide : 15≤99) (show pc≤h by omega)
      have c₃ := linear_pre_bound bump bw (by intro p hp x hx;exact (show ∀ p ∈ bump, ∀ x ∈ literals p,x≤99 by decide) _ hp _ hx |>.trans (by dsimp [a] at hbase;omega))
      change linearCost bump w ≤ 13*(h+1)*3^3 at c₃
      have cu := Nat.mul_le_mul_left 9 (Nat.mul_le_mul_right (unit h) (Nat.add_le_add_right ht 1))
      change jc 98 (pc+layers.size) m + (9*(((words j).length+1)*unit h)+linearCost bump w) + jc 15 pc u + (r*roundBudget h N+3*(h+101)) ≤ _
      rw [length_words];have eqB : roundBudget h N = 9*((N+1)*unit h) + 13*(h+1)*3^3 + 10*(h+101) := rfl
      clear * - c₁ c₂ c₃ cu eqB; omega

end TrianglePrep

namespace TrianglePrep
open TriangleRAM TriangleRAM.WordTest MinrankTW


theorem generate_bounds_runs (k b pc h : ℕ) (m : Mem) (hb : Bounded h m) (hz : m 15=0)
    (hs : m 96=b) (hk : m 98=k) (hlo : 4096 ≤ b) (hval : 16^k ≤ h)
    (hheap : b+1+k*9^k ≤ h) (hpc : pc+generate.size ≤ h) :
    ∃ w, b ≤ w 96 ∧ w 91 ≤ b+1+k*9^k ∧ Bounded h w ∧ Frame b (1+k*9^k) m w ∧ Holds w (w 96) (words k) ∧
      w 97=9^k ∧ w 91=w 96+9^k ∧ w 98=0 ∧
      Runs generate pc m w (13*(h+1)*3^4 + (k*roundBudget h (9^k)+3*(h+101))) := by
  let w := boot.foldl (fun w op => op.exec w) m
  have fr : ∀ i, i≠93 → i≠97 → i≠91 → i≠b → w i=m i := by
    intro i hi hj hl hw; simp [w,boot,Function.update_apply,hs,hi,hj,hl,hw]
  have ef : w 93=1 ∧ w 97=1 ∧ w 91=b+1 ∧ w b=0 := by
    have h₁ : b≠93 := by omega
    have h₂ : b≠97 := by omega
    have h₃ : b≠91 := by omega
    simp [w,boot,Function.update_apply,hs,hz,h₁,h₂,h₃,Ne.symm h₁,Ne.symm h₂,Ne.symm h₃]
  obtain ⟨e93,e97,e91,eb⟩ := ef
  have bw : Bounded h w := by
    intro i;by_cases a : i=93; · subst i;omega
    by_cases c : i=97; · subst i;omega
    by_cases d : i=91; · subst i;omega
    by_cases e : i=b; · subst i;omega
    rw [fr _ a c d e];exact hb _
  have z := (fr 15 (by decide) (by decide) (by decide) (by (clear * - hlo e91; omega) )).trans hz
  have st := (fr 96 (by decide) (by decide) (by decide) (by (clear * - hlo e91; omega) )).trans hs
  have kt := (fr 98 (by decide) (by decide) (by decide) (by (clear * - hlo e91 st; omega) )).trans hk
  have base : Holds w b (words 0) := holds_cons.mpr ⟨eb,holds_nil w (b+1)⟩
  obtain ⟨v,low,high,bv,fv,hh,h97,h91,h98,run⟩ := layers_bounds_runs k 0 (9^k) (pc:=pc+(linear boot).size) w bw z e93 st e97 kt e91 hlo base
    (by simp) (by simpa using hval) (by simpa using hheap) (by simpa [generate,Cmd.size,Nat.add_assoc] using hpc)
  simp only [Nat.zero_add,pow_zero] at fv hh h97 h91
  refine ⟨v,low,by simpa using high,bv,?_,hh,h97,h91,h98,?_⟩
  · intro i hi;obtain ⟨ir,ih⟩ := hi
    rw [fv i ⟨ir,by omega⟩,fr _ (by (clear * - hlo e91 st ir ih; omega) ) (by (clear * - hlo e91 st ir ih; omega) ) (by (clear * - hlo e91 st ir ih; omega) ) (by (clear * - e91 st ih; omega) )]
  · have cb := linear_pre_bound boot hb (by intro p hp x hx;exact ((show ∀ p ∈ boot, ∀ x ∈ literals p,x≤98 by decide) _ hp _ hx).trans (by (clear * - hlo hheap e91 st low high h97 h91; omega) ))
    exact (seq_runs ((linear_runs boot pc m).weaken cb) run)

end TrianglePrep

namespace TriangleLocal
open TriangleRAM TriangleRAM.WordTest TriangleCover.Words MinrankTW

abbrev afterOps (l : List Op) (m : Mem) : Mem := l.foldl (fun w op => op.exec w) m
def fuelOps : List Op := [.add 131 131 143, .sub 142 142 144]
def fuelLoop := Cmd.whileNZ 142 (linear fuelOps)
def jumping (pc h : ℕ) := 300+pc+h+fuelLoop.size
def fuelTick (pc h : ℕ) := 2*jumping pc h+13*(h+1)*9
private theorem fuelJ {m : Mem} {h : ℕ} (H : Bounded h m) {r t pc : ℕ} (hr : r ≤ 142)
    (ht : t ≤ pc+fuelLoop.size) : jc r t m ≤ jumping pc h := by
  have := H r; have := logLen_num (m r); have := logLen_num t; have := logLen_num r
  unfold jc jumping;omega

theorem fuel_runs (pc h k a x : ℕ) (m : Mem) (H : Bounded h m) (hl : 4096 ≤ h)
    (z : m 15=0) (hk : m 142=k) (hm : m 143=a) (hu : m 144=1) (hx : m 131=x)
    (bound : x+k*a ≤ h) : ∃ w, Bounded h w ∧ w 131=x+k*a ∧
    (∀ i, i ≠ 131 → i ≠ 142 → w i=m i) ∧ Runs fuelLoop pc m w (k*fuelTick pc h+jumping pc h) := by
  induction k generalizing x m with
  | zero => refine ⟨m,H,by simpa using hx,fun _ _ _ => rfl,?_⟩
            simpa [fuelLoop] using (while_zero (b:=linear fuelOps) (pc:=pc) hk).weaken (fuelJ H (by decide) (by rfl))
  | succ k ih =>
    let v := afterOps fuelOps m
    have v131 : v 131=x+a := by simp [v,afterOps,fuelOps,hx,hm]
    have v142 : v 142=k := by simp [v,afterOps,fuelOps,hk,hu]
    have vf (i : ℕ) (p : i ≠ 131) (q : i ≠ 142) : v i=m i := by simp [v,afterOps,fuelOps,Function.update_apply,p,q]
    have hs : x+a+k*a=x+(k+1)*a := by ring
    have bh : x+a+k*a≤h := hs ▸ bound
    have Hv : Bounded h v := by
      intro i;by_cases hi : i=131;· subst i;omega
      by_cases hj : i=142;· subst i;have := H 142;omega
      rw [vf i hi hj];exact H _
    have vz := (vf _ (by decide) (by decide)).trans z
    obtain ⟨w,bw,hw,fw,run⟩ := ih (x+a) v Hv vz v142 ((vf _ (by decide) (by decide)).trans hm)
      ((vf _ (by decide) (by decide)).trans hu) v131 bh
    refine ⟨w,bw,hw.trans hs,fun i p q => (fw _ p q).trans (vf _ p q),?_⟩
    have cb := linear_pre_bound fuelOps H (fun op ho j hj =>
      ((show ∀ op ∈ fuelOps, ∀ j ∈ literals op, j ≤ 4096 by decide) _ ho _ hj).trans hl)
    change linearCost fuelOps m ≤ 13*(h+1)*9 at cb
    apply (while_step (pc:=pc) (b:=linear fuelOps) (show m 142≠0 by omega) vz (linear_runs fuelOps _ m) run).weaken
    have hJ := fuelJ (pc:=pc) (t:=pc+fuelLoop.size) H (r:=142) (by decide) (by rfl)
    have hB := fuelJ (pc:=pc) (t:=pc) Hv (r:=15) (by decide) (Nat.le_add_right ..)
    change jc 142 (pc+fuelLoop.size) m + linearCost fuelOps m + jc 15 pc v + (k*fuelTick pc h+jumping pc h) ≤ _
    rw [Nat.succ_mul];unfold fuelTick;omega
end TriangleLocal

namespace TriangleLocal
open TriangleRAM TriangleRAM.WordTest TriangleCover.Words MinrankTW

def start : List Op := [.add 96 141 15, .add 98 140 15]
def saveCandidates : List Op := [.add 120 96 15,.add 121 97 15,.add 73 91 15,.add 96 91 15,.add 98 140 15]
def initRound : List Op := [.const 41 1024, .add 64 140 15, .sub 74 91 73, .add 130 91 15,
  .const 131 1, .add 142 140 15, .add 143 121 121, .add 144 143 143, .add 144 144 144,
  .add 144 144 144, .add 143 143 144, .const 144 1]

def oneCost (as : List Op) (h : ℕ) := 13*(h+1)*3^as.length
private theorem small_run (l : List Op) (pc h : ℕ) (m : Mem) (hb : Bounded h m) (hl : 4096 ≤ h)
    (hs : ∀ op ∈ l, ∀ j ∈ literals op, j ≤ 4096) : Runs (linear l) pc m (afterOps l m) (oneCost l h) :=
  (linear_runs l pc m).weaken (linear_pre_bound l hb fun op ho j hj => (hs _ ho _ hj).trans hl)

private theorem start_fx (m : Mem) (z : m 15=0) : let w := afterOps start m
    w 96=m 141 ∧ w 98=m 140 ∧ ∀ i, i≠96 → i≠98 → w i=m i := by
  dsimp only
  refine ⟨?_ ,?_ ,?_⟩
  · change (m 141+m 15) = m 141; rw [z,Nat.add_zero]
  · change (m 140+m 15) = m 140; rw [z,Nat.add_zero]
  · intro i h96 h98
    simp only [afterOps,start,List.foldl_cons,List.foldl_nil,exec_const,exec_add,exec_sub,Function.update_of_ne h96, Function.update_of_ne h98]

private theorem save_fx (m : Mem) (z : m 15=0) : let w := afterOps saveCandidates m
    w 120=m 96 ∧ w 121=m 97 ∧ w 73=m 91 ∧ w 96=m 91 ∧ w 98=m 140 ∧
    ∀ i, i≠120 → i≠121 → i≠73 → i≠96 → i≠98 → w i=m i := by
  dsimp only
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_⟩
  · change (m 96+m 15) = m 96; rw [z,Nat.add_zero]
  · change (m 97+m 15) = m 97; rw [z,Nat.add_zero]
  · change (m 91+m 15) = m 91; rw [z,Nat.add_zero]
  · change (m 91+m 15) = m 91; rw [z,Nat.add_zero]
  · change (m 140+m 15) = m 140; rw [z,Nat.add_zero]
  · intro i h120 h121 h73 h96 h98
    simp only [afterOps,saveCandidates,List.foldl_cons,List.foldl_nil,exec_const,exec_add,exec_sub,Function.update_of_ne h120, Function.update_of_ne h121, Function.update_of_ne h73, Function.update_of_ne h96, Function.update_of_ne h98]

private theorem round_fx (m : Mem) (z : m 15=0) : let w := afterOps initRound m
    w 41=1024 ∧ w 64=m 140 ∧ w 74=m 91-m 73 ∧ w 130=m 91 ∧ w 131=1 ∧ w 142=m 140 ∧
    w 143=18*m 121 ∧ w 144=1 ∧
    ∀ i, i≠41 → i≠64 → i≠74 → i≠130 → i≠131 → i≠142 → i≠143 → i≠144 → w i=m i := by
  dsimp only
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_⟩
  · change 1024 = 1024; rfl
  · change (m 140+m 15) = m 140; rw [z,Nat.add_zero]
  · change (m 91-m 73) = m 91-m 73; rfl
  · change (m 91+m 15) = m 91; rw [z,Nat.add_zero]
  · change 1 = 1; rfl
  · change (m 140+m 15) = m 140; rw [z,Nat.add_zero]
  · change ((m 121+m 121)+((((m 121+m 121)+(m 121+m 121))+((m 121+m 121)+(m 121+m 121)))+(((m 121+m 121)+(m 121+m 121))+((m 121+m 121)+(m 121+m 121))))) = 18*m 121; omega
  · change 1 = 1; rfl
  · intro i h41 h64 h74 h130 h131 h142 h143 h144
    simp only [afterOps,initRound,List.foldl_cons,List.foldl_nil,exec_const,exec_add,exec_sub,Function.update_of_ne h41, Function.update_of_ne h64, Function.update_of_ne h74, Function.update_of_ne h130, Function.update_of_ne h131, Function.update_of_ne h142, Function.update_of_ne h143, Function.update_of_ne h144]


private theorem reg_bounds (m : Mem) {h : ℕ} (H : Bounded h m) (z : m 15=0) :
    Bounded h (afterOps start m) ∧ Bounded h (afterOps saveCandidates m) ∧
    (1024 ≤ h → 18*m 121 ≤ h → Bounded h (afterOps initRound m)) := by
  obtain ⟨a,b,f⟩ := start_fx m z;obtain ⟨d,e,g,i,j,F⟩ := save_fx m z
  refine ⟨?_,?_,?_⟩
  · intro p;by_cases A : p=96;· subst p;rw [a];exact H _
    by_cases B : p=98;· subst p;rw [b];exact H _
    rw [f p A B];exact H _
  · intro p;by_cases A : p=120;· subst p;rw [d];exact H _
    by_cases B : p=121;· subst p;rw [e];exact H _
    by_cases C : p=73;· subst p;rw [g];exact H _
    by_cases D : p=96;· subst p;rw [i];exact H _
    by_cases E : p=98;· subst p;rw [j];exact H _
    rw [F p A B C D E];exact H _
  · intro h1 h18 p;obtain ⟨a,b,c,d,e,f,g,i,F⟩ := round_fx m z
    by_cases A : p=41;· subst p;omega
    by_cases B : p=64;· subst p;rw [b];exact H _
    by_cases C : p=74;· subst p;rw [c];exact (Nat.sub_le ..).trans (H _)
    by_cases D : p=130;· subst p;rw [d];exact H _
    by_cases E : p=131;· subst p;omega
    by_cases J : p=142;· subst p;rw [f];exact H _
    by_cases K : p=143;· subst p;omega
    by_cases L : p=144;· subst p;omega
    rw [F p A B C D E J K L];exact H _

end TriangleLocal

namespace TriangleLocal
open TriangleRAM TriangleRAM.WordTest TriangleCover.Words MinrankTW
open TrianglePrep (Holds)

def installHit := linear (initOps localHit 1024)
def prepare := (linear start).seq (TrianglePrep.generate.seq ((linear saveCandidates).seq
  (TrianglePrep.RowScan.generator.seq (installHit.seq ((linear initRound).seq fuelLoop)))))
def candCost (k h : ℕ) := 13*(h+1)*3^4 + (k*TrianglePrep.roundBudget h (9^k)+3*(h+101))
def runCost (pc h k : ℕ) :=
  let p := pc+(linear start).size+TrianglePrep.generate.size+(linear saveCandidates).size
  let q := p+TrianglePrep.RowScan.generator.size+installHit.size+(linear initRound).size
  oneCost start h+(candCost k h+(oneCost saveCandidates h+(TrianglePrep.RowScan.generatorCost p h k+
    (13*(h+1)*3^1024+(oneCost initRound h+(k*fuelTick q h+jumping q h))))))

def Safe (b k i : ℕ) := (i < 32 ∨ 41 < i) ∧ i ≠ 64 ∧ i ≠ 73 ∧ i ≠ 74 ∧ (i < 90 ∨ 99 < i) ∧
    i ≠ 120 ∧ i ≠ 121 ∧ i ≠ 130 ∧ i ≠ 131 ∧ (i < 142 ∨ 144 < i) ∧ (i < 1024 ∨ 2048 ≤ i) ∧ (i < b ∨ spaceEnd b k ≤ i)

private theorem holds_of_array (m : Mem) (a : ℕ) (xs : List ℕ) (hx : TrianglePrep.RowScan.array m a xs) : Holds m a xs := by
  induction xs generalizing a with
  | nil => exact TrianglePrep.holds_nil m a
  | cons x xs ih => exact TrianglePrep.holds_cons.mpr ⟨hx.1,ih _ hx.2⟩

private theorem below_nat {a b c : Nat} (ha : a ≤ b) (hc : c < a) : c ≠ b := Nat.ne_of_lt (Nat.lt_of_lt_of_le hc ha)
private theorem not_reg {i lo hi j : Nat} (ho : i < lo ∨ hi < i) (hl : lo ≤ j) (hh : j ≤ hi) : i ≠ j := by omega
private theorem above_nat {a b c : Nat} (ha : a ≤ b) (hc : c < a) : b ≠ c := (below_nat ha hc).symm
private theorem portion_le (p a b c : Nat) : p+a+b ≤ p+(a+(b+c)) := by omega
private theorem port_range {b a c d x : Nat} (hb : b ≤ a) (hd : a+c ≤ d) (hi : x < b ∨ d ≤ x) :
    x < a ∨ a+c ≤ x := hi.imp (fun lt => lt.trans_le hb) (fun h => hd.trans h)
private theorem subset_heap {b x : Nat} (hb : 4096 ≤ b) (hx : b ≤ x) : 4096 ≤ x := hb.trans hx
private theorem cap_head (p h : Nat) (hcap : p+prepare.size ≤ h) : p+(linear start).size+TrianglePrep.generate.size ≤ h :=
  by
  simp only [prepare,Cmd.size] at hcap; omega
theorem prepares (pc h k b : ℕ) (m : Mem) (hm : Bounded h m) (z : m 15=0) (hk : m 140=k) (hb : m 141=b)
    (hl : 4096 ≤ b) (hv : 16^k ≤ h) (heap : spaceEnd b k ≤ h)
    (hpc : pc+prepare.size ≤ h) (h18 : 18*9^k ≤ h) (hfuel : fuel k ≤ h) :
    ∃ w, Bounded h w ∧ Ready w b k ∧ (∀ i, Safe b k i → w i=m i) ∧ Runs prepare pc m w (runCost pc h k) := by
  have hE : b+1+k*9^k+64^k ≤ h := heap
  have wide : 4096 ≤ h := hl.trans ((Nat.le_add_right b _).trans (by simpa [Nat.add_assoc] using hE))
  let m1 := afterOps start m
  obtain ⟨s96,s98,sf⟩ := start_fx m z
  have m1z : m1 15=0 := (sf _ (by decide) (by decide)).trans z
  have hm1 : Bounded h m1 := (reg_bounds m hm z).1
  let pc2 := pc+(linear start).size
  let pc3 := pc2+TrianglePrep.generate.size
  let pc4 := pc3+(linear saveCandidates).size
  let pc5 := pc4+TrianglePrep.RowScan.generator.size
  let pc6 := pc5+installHit.size
  let pc7 := pc6+(linear initRound).size
  have pcok := cap_head pc h hpc
  obtain ⟨v,clow,endBound,bv,fv,cdata,cCount,cEnd,c98,cRun⟩ :=
    TrianglePrep.generate_bounds_runs k b pc2 h m1 hm1 m1z (s96.trans hb) (s98.trans hk) hl hv ((Nat.le_add_right (b+1+k*9^k) (64^k)).trans hE) pcok
  let c := v 96; let r := v 91
  have rc : r=c+9^k := cEnd
  have rlo : 4096 ≤ r := rc ▸ Nat.le_add_right c _ |>.trans' (hl.trans clow)
  have rheap : r+64^k ≤ h := (Nat.add_le_add_right endBound _).trans hE
  have vOld (i : ℕ) (lo : i < 4096) (reg : i < 90 ∨ 99 < i) : v i=m i :=
    (fv i ⟨reg,Or.inl (lo.trans_le hl)⟩).trans (sf _ (by clear * - reg; omega) (by clear * - reg; omega))
  have vz := (vOld 15 (by decide) (by decide)).trans z
  let m2 := afterOps saveCandidates v
  obtain ⟨p120,p121,p73,p96,p98,pf⟩ := save_fx v vz
  have m2z : m2 15=0 := (pf _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans vz
  have m2k : m2 98=k := p98.trans ((vOld 140 (by decide) (by decide)).trans hk)
  have hm2 : Bounded h m2 := (reg_bounds v bv vz).2.1
  obtain ⟨u,bu,u91,udata,uf,uRun⟩ := TrianglePrep.RowScan.generate_rows pc4 h k r m2 hm2 m2z m2k p96 rlo rheap
  let l := loaded localHit 1024 u
  obtain ⟨tL,bl,keepL,hRun⟩ := run_install localHit pc5 (h:=h) (by (clear * - wide; omega) ) u bu
  have lf (i : ℕ) (H : i < 1024 ∨ 2048 ≤ i) : l i=u i := by simp [l,loaded];omega
  have lOld (i : ℕ) (h1 : i < 32 ∨ 41 < i) (h2 : i < 90 ∨ 99 < i) (h3 : i < 1024) : l i = m2 i :=
    (lf _ (Or.inl h3)).trans (uf _ h1 h2 (Or.inl h3) (Or.inl ((h3.trans_le (by decide : 1024 ≤ 4096)).trans_le rlo)))
  have l15 := (lOld 15 (by decide) (by decide) (by decide)).trans m2z
  have l120 : l 120=c := (lOld _ (by decide) (by decide) (by decide)).trans p120
  have l121 : l 121=9^k := (lOld _ (by decide) (by decide) (by decide)).trans (p121.trans cCount)
  have l73 : l 73=r := (lOld _ (by decide) (by decide) (by decide)).trans p73
  have l91 : l 91=r+(initialRows k).length := (keepL _ (by decide)).trans u91
  have l140 : l 140=k := (lOld _ (by decide) (by decide) (by decide)).trans ((pf _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((vOld _ (by decide) (by decide)).trans hk))
  let m3 := afterOps initRound l
  obtain ⟨q41,q64,q74,q130,q131,q142,q143,q144,qf⟩ := round_fx l l15
  have qm : Bounded h m3 := (reg_bounds l bl l15).2.2 (by (clear * - wide; omega) ) (l121.symm ▸ h18)
  have qz : m3 15=0 := (qf _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans l15
  obtain ⟨w,bw,w131,wf,wRun⟩ := fuel_runs pc7 h k (18*9^k) 1 m3 qm wide qz (q142.trans l140)
    (by simpa [l121] using q143) q144 q131 (by unfold fuel at hfuel; convert hfuel using 1 <;> ring)
  have post (i : ℕ) (p : i≠41) (q : i≠64) (r : i≠74) (s : i≠130) (t : i≠131) (v : i≠142) (x : i≠143) (y : i≠144) : w i=l i :=
    (wf _ t v).trans (qf _ p q r s t v x y)
  have S120 : w 120=c := (post _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans l120
  have S73 : w 73=r := (post _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans l73
  have S130 := (wf 130 (by decide) (by decide)).trans (q130.trans l91)
  have phigh (i : ℕ) (hi : 145 ≤ i) : w i=l i :=
    post _ (above_nat hi (by decide)) (above_nat hi (by decide)) (above_nat hi (by decide)) (above_nat hi (by decide))
      (above_nat hi (by decide)) (above_nat hi (by decide)) (above_nat hi (by decide)) (above_nat hi (by decide))
  have finalHeap (i : ℕ) (hi : 4096 ≤ i) : w i=u i := (phigh _ ((by decide : 145 ≤ 4096).trans hi)).trans (lf i (Or.inr ((by decide : 2048 ≤ 4096).trans hi)))
  refine ⟨w,bw,?_,?_,?_⟩
  · constructor
    · intro a ha d hd; rw [phigh _ (by omega)]; exact tL _ ha _ hd
    · exact (wf _ (by decide) (by decide)).trans q41
    · exact (wf _ (by decide) (by decide)).trans (q64.trans l140)
    · rw [S120];exact clow
    · exact (post _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans l121
    · rw [S120,← TrianglePrep.words_eq_candidates]
      apply TrianglePrep.holds_congr (m:=v) _ cdata
      intro i lo hi;rw [TrianglePrep.length_words] at hi
      have big : 4096 ≤ i := (hl.trans clow).trans lo
      rw [finalHeap _ big, uf i (Or.inr ((by decide : 41 < 4096).trans_le big)) (Or.inr ((by decide : 99 < 4096).trans_le big)) (Or.inr ((by decide : 2048 ≤ 4096).trans big)) (Or.inl (rc.symm ▸ hi))]
      exact pf i (above_nat big (by decide)) (above_nat big (by decide)) (above_nat big (by decide)) (above_nat big (by decide)) (above_nat big (by decide))
    · rw [S73,S120];exact rc
    · calc w 74 = l 91 - l 73 := (wf _ (by decide) (by decide)).trans q74
           _ = _ := by rw [l91,l73,Nat.add_sub_cancel_left]
    · rw [S73];exact TrianglePrep.holds_congr (fun i lo _ => finalHeap i (rlo.trans lo)) (holds_of_array u r _ udata)
    · rw [S73];exact S130
    · rw [S130];change _ ≤ b+1+k*9^k+64^k
      have hl' : (initialRows k).length ≤ 64^k := by simpa [initialRows] using (List.length_filter_le (validWord k) (List.range (64^k)))
      exact (Nat.add_le_add endBound hl')
    · rw [w131];unfold fuel;ring
  · intro i Hi;rcases Hi with ⟨h32,h64,h73,h74,h90,h120,h121,h130,h131,h142,h1024,hbnd⟩
    have hpre : i < b ∨ b+(1+k*9^k) ≤ i := hbnd.imp_right fun H => by
      rw [← Nat.add_assoc];exact (Nat.le_add_right _ _).trans H
    have hrange : i < r ∨ r+64^k ≤ i := port_range (clow.trans (rc ▸ Nat.le_add_right c _)) (Nat.add_le_add_right endBound _) hbnd
    exact (post i (not_reg h32 (by decide) (by decide)) h64 h74 h130 h131 (not_reg h142 (by decide) (by decide)) (not_reg h142 (by decide) (by decide)) (not_reg h142 (by decide) (by decide))).trans <| (lf _ h1024).trans <|
      (uf _ h32 h90 h1024 hrange).trans <| (pf _ h120 h121 h73 (not_reg h90 (by decide) (by decide)) (not_reg h90 (by decide) (by decide))).trans <|
      (fv i ⟨h90,hpre⟩).trans (sf i (not_reg h90 (by decide) (by decide)) (not_reg h90 (by decide) (by decide)))
  · have r1 := small_run start pc h m hm wide (by decide)
    have r3 := small_run saveCandidates pc3 h v bv wide (by decide)
    have r6 := small_run initRound pc6 h l bl wide (by decide)
    exact seq_runs r1 (seq_runs cRun (seq_runs r3 (seq_runs uRun (seq_runs hRun (seq_runs r6 wRun)))))
end TriangleLocal

namespace TriangleLocal
open TriangleRAM TriangleRAM.WordTest TriangleCover.Words MinrankTW

def high (b pc n : ℕ) := b+pc+prepare.size+4096+22*(2*(n+2))^9

theorem high_ok {k n : ℕ} (hw : k≤(n+2).size) (b pc : ℕ) :
    16^k ≤ high b pc n ∧ spaceEnd b k ≤ high b pc n ∧ pc+prepare.size ≤ high b pc n ∧
    18*9^k ≤ high b pc n ∧ fuel k ≤ high b pc n := by
  let X := 2*(n+2)
  have x1 : 1 ≤ X := by dsimp [X];omega
  have P : 64^k ≤ X^8 := TrianglePrep.row_power_bound hw
  have Q : 9^k ≤ X^8 := (Nat.pow_le_pow_left (by decide : 9≤64) _).trans P
  have R : 16^k ≤ X^8 := (Nat.pow_le_pow_left (by decide : 16≤64) _).trans P
  have K : k ≤ X := by
    have HS : 0 < (n+2).size := Nat.size_pos.mpr (by omega)
    have hh := Nat.lt_size.mp (show (n+2).size-1 < (n+2).size by omega)
    have p : 2^k ≤ X := calc
      _ ≤ 2^(n+2).size := Nat.pow_le_pow_right (by decide) hw
      _ = 2^((n+2).size-1)*2 := by rw [← Nat.pow_succ]; congr 1;omega
      _ ≤ _ := by dsimp [X];omega
    exact (Nat.le_of_lt Nat.lt_two_pow_self).trans p
  have Z : k*9^k ≤ X^9 := calc
    _ ≤ X*X^8 := Nat.mul_le_mul K Q
    _ = _ := by ring
  have W : X^8 ≤ X^9 := Nat.pow_le_pow_right (by omega) (by decide)
  have eqf : fuel k = 18*(k*9^k)+1 := by unfold fuel;ring
  change _ ≤ b+pc+prepare.size+4096+22*X^9 ∧ _
  simp only [high,spaceEnd,eqf];change 16^k ≤ _ ∧ b+1+k*9^k+64^k ≤ b+pc+prepare.size+4096+22*X^9 ∧
    pc+prepare.size ≤ b+pc+prepare.size+4096+22*X^9 ∧ 18*9^k ≤ b+pc+prepare.size+4096+22*X^9 ∧
    18*(k*9^k)+1 ≤ b+pc+prepare.size+4096+22*X^9
  omega

private def Major (f : Env → ℕ) := ∃ C d : ℕ, ∀ e, f e ≤ C*(e.h+1)^d
private theorem Mconst (n : ℕ) : Major fun _ => n := ⟨n,0,by simp⟩
private theorem Mh : Major fun e => e.h := ⟨1,1,by intro; simp⟩
private theorem Mpc : Major fun e => e.pc := ⟨1,1,by intro e;simp;have := e.pc_le;omega⟩
private theorem Mk : Major fun e => e.k := ⟨1,1,by intro e;simp;have := e.k_le;omega⟩
private theorem M9 : Major fun e => 9^e.k := ⟨1,1,by intro e;simp;have := e.nine;omega⟩
private theorem M64 : Major fun e => 64^e.k := ⟨1,1,by intro e;simp;have := e.sixtyFour;omega⟩
private theorem Mplus {f g} (a : Major f) (b : Major g) : Major fun e => f e+g e := by
  obtain ⟨C,d,H⟩ := a;obtain ⟨K,s,B⟩ := b
  refine ⟨C+K,d+s,fun e => ?_⟩
  have I : (e.h+1)^d ≤ (e.h+1)^(d+s) := Nat.pow_le_pow_right (by omega) (by omega)
  have J : (e.h+1)^s ≤ (e.h+1)^(d+s) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [Nat.add_mul];exact Nat.add_le_add ((H e).trans (Nat.mul_le_mul_left _ I)) ((B e).trans (Nat.mul_le_mul_left _ J))
private theorem Mmul {f g} (a : Major f) (b : Major g) : Major fun e => f e*g e := by
  obtain ⟨C,d,H⟩ := a;obtain ⟨K,s,B⟩ := b
  refine ⟨C*K,d+s,fun e => ?_⟩
  calc _ ≤ (C*(e.h+1)^d)*(K*(e.h+1)^s) := Nat.mul_le_mul (H _) (B _)
       _ = _ := by rw [pow_add];ring
private theorem Mlog {f} (a : Major f) : Major fun e => logLen (f e) := by
  obtain ⟨C,d,H⟩ := Mplus a (Mconst 1)
  exact ⟨C,d,fun e => (logLen_num _).trans (H e)⟩


theorem prepare_cost_bound : ∃ C d : ℕ, ∀ pc h k, pc ≤ h → k ≤ h → 9^k ≤ h → 64^k ≤ h →
    runCost pc h k ≤ C*(h+1)^d := by
  have H : Major (fun e => runCost e.pc e.h e.k) := by
    let p := fun e : Env => e.pc+(linear start).size+TrianglePrep.generate.size+(linear saveCandidates).size
    let q := fun e : Env => p e+TrianglePrep.RowScan.generator.size+installHit.size+(linear initRound).size
    have hp : Major p := Mplus (Mplus (Mplus Mpc (Mconst _)) (Mconst _)) (Mconst _)
    have hq : Major q := Mplus (Mplus (Mplus hp (Mconst _)) (Mconst _)) (Mconst _)
    have H1 := Mplus Mh (Mconst 1)
    have lin (a : ℕ) : Major (fun e => 13*(e.h+1)*3^a) := Mmul (Mmul (Mconst 13) H1) (Mconst (3^a))
    have u : Major (fun e => TrianglePrep.unit e.h) := by
      have t : Major (fun e => TrianglePrep.tick e.h e.h) :=
        Mplus (Mplus (Mconst 100) (Mmul (Mconst 3) (Mplus (Mplus (Mplus Mh Mh) (Mconst TrianglePrep.extend.size)) (Mconst 100)))) (lin TrianglePrep.body.length)
      have c : Major (fun e => TrianglePrep.exitC e.h e.h) := Mplus (Mplus (Mplus (Mconst 100) Mh) Mh) (Mconst TrianglePrep.extend.size)
      exact Mplus (Mplus t c) (lin 3)
    have round : Major (fun e => TrianglePrep.roundBudget e.h (9^e.k)) :=
      Mplus (Mplus (Mmul (Mconst 9) (Mmul (Mplus M9 (Mconst 1)) u)) (lin 3)) (Mmul (Mconst 10) (Mplus Mh (Mconst 101)))
    have candidate : Major (fun e => candCost e.k e.h) :=
      Mplus (lin 4) (Mplus (Mmul Mk round) (Mmul (Mconst 3) (Mplus Mh (Mconst 101))))
    have j (r : ℕ) {addr : Env → ℕ} (A : Major addr) : Major (fun e => 1+logLen r+logLen (addr e)+(e.h+1)) :=
      Mplus (Mplus (Mconst (1+logLen r)) (Mlog A)) H1
    have ex {P : Env → ℕ} (PP : Major P) : Major (fun e => exitBound e.h (P e)) := j 32 (Mplus PP (Mconst loop.size))
    have it {P : Env → ℕ} (PP : Major P) : Major (fun e => iterBound e.h (P e)) :=
      Mplus (Mplus (ex PP) (lin TriangleRAM.WordTest.body.length)) (Mplus (Mplus (Mconst (1+logLen 15)) (Mlog PP)) (Mconst 1))
    let gp := fun e : Env => p e+TrianglePrep.RowScan.install.size+(linear TrianglePrep.RowScan.startOps).size
    have gpP : Major gp := Mplus (Mplus hp (Mconst _)) (Mconst _)
    let sp := fun e : Env => gp e+TrianglePrep.RowScan.power.size
    have spP : Major sp := Mplus gpP (Mconst _)
    let bp := fun e : Env => sp e+1+5
    have bpP : Major bp := Mplus (Mplus spP (Mconst 1)) (Mconst 5)
    have cb : Major (fun e => TrianglePrep.RowScan.cb (sp e+1) e.h e.k) :=
      Mplus (Mplus (Mmul (Mmul (Mconst 13) H1) (Mconst (3^5+3^5))) (Mmul Mk (it bpP))) (ex bpP)
    have sc : Major (fun e => TrianglePrep.RowScan.budget (sp e) e.h e.k (64^e.k)) := by
      have hd := j 99 (Mplus spP (Mconst TrianglePrep.RowScan.scan.size))
      exact Mplus (Mmul M64 (Mplus (Mplus hd cb) (j 15 spP))) hd
    have rows : Major (fun e => TrianglePrep.RowScan.generatorCost (p e) e.h e.k) := by
      have hd := j 95 spP
      have pC := Mplus (Mplus hd (lin 7)) (j 15 gpP)
      exact Mplus (lin 1024) (Mplus (lin 6) (Mplus (Mplus (Mmul Mk pC) hd) sc))
    have J : Major (fun e => jumping (q e) e.h) := Mplus (Mplus (Mplus (Mconst 300) hq) Mh) (Mconst fuelLoop.size)
    have T : Major (fun e => fuelTick (q e) e.h) := Mplus (Mmul (Mconst 2) J) (Mmul (Mmul (Mconst 13) H1) (Mconst 9))
    exact Mplus (lin start.length) (Mplus candidate (Mplus (lin saveCandidates.length) (Mplus rows
      (Mplus (lin 1024) (Mplus (lin initRound.length) (Mplus (Mmul Mk T) J))))))
  obtain ⟨C,d,H⟩ := H
  exact ⟨C,d,fun pc h k A B D E => H ⟨h,pc,k,A,B,D,E⟩⟩
end TriangleLocal



namespace TriangleSearchScale

theorem literal (v : ℕ) {s : ℕ} (hs : 0 < s) : v ≤ v*s := Nat.le_mul_of_pos_right _ hs

theorem atom {x v s : ℕ} (h : x ≤ s) (h1 : 0 < v) : x ≤ v*s := h.trans (Nat.le_mul_of_pos_left _ h1)

theorem plus {x y u v s : ℕ} (a : x ≤ u*s) (b : y ≤ v*s) : x+y ≤ (u+v)*s :=
  (Nat.add_le_add a b).trans_eq (Nat.add_mul ..).symm

theorem left (c : ℕ) {x u s : ℕ} (h : x ≤ u*s) : c*x ≤ (c*u)*s :=
  (Nat.mul_le_mul_left c h).trans_eq (Nat.mul_assoc ..).symm

theorem right (c : ℕ) {x u s : ℕ} (h : x ≤ u*s) : x*c ≤ (u*c)*s :=
  (Nat.mul_le_mul_right c h).trans_eq (Nat.mul_right_comm ..)

end TriangleSearchScale

namespace TriangleCover.WordScan
open TriangleRAM TriangleRAM.WordTest TriangleCover.Words MinrankTW



def prepOps : List Op := [.load 33 66, .add 32 64 15, .add 34 65 15, .const 35 1, .const 36 1]
private theorem prepOps_literal_limit : ∀ p ∈ prepOps, ∀ x ∈ literals p, x ≤ 4096 := by decide
def putOps (compact : Bool) : List Op := if compact then [.load 68 66,.store 70 68] else []
def bumpOps : List Op := [.const 71 1,.sub 72 71 36,.add 69 69 36,.add 70 70 72,.add 66 66 71,.sub 67 67 71]
private theorem bumpOps_literal_limit : ∀ p ∈ bumpOps, ∀ x ∈ literals p, x ≤ 4096 := by decide
def micro (ops : List Op) (m : Mem) := ops.foldl (fun w op => op.exec w) m
def core (compact : Bool) : Cmd := .seq (linear prepOps) (.seq loop (.seq (linear (putOps compact)) (linear bumpOps)))
def scan (compact : Bool) : Cmd := .whileNZ 67 (core compact)

abbrev clean (i : ℕ) := (i < 32 ∨ 40 < i) ∧ (i < 66 ∨ 72 < i)

def Arr (m : Mem) : ℕ → List ℕ → Prop
  | _, [] => True
  | a,p::ps => m a = p ∧ Arr m (a+1) ps

theorem Arr.congr {m v : Mem} {a : ℕ} {ps : List ℕ} (h : Arr m a ps)
    (hf : ∀ i, a ≤ i → i < a + ps.length → v i=m i) : Arr v a ps := by
  induction ps generalizing a with
  | nil => trivial
  | cons p ps ih =>
    obtain ⟨hp,hps⟩ := h
    exact ⟨(hf a (by omega) (by simp)).trans hp,ih hps (fun i hl hu => hf i (by omega) (by simp;omega))⟩

private def writesIn (lo hi : ℕ) : Op → Bool
  | .const d _ | .load d _ | .add d _ _ | .sub d _ _ | .half d _ => decide (lo ≤ d ∧ d ≤ hi)
  | .store _ _ => false
private theorem op_in_band (op : Op) {m : Mem} {i lo hi : ℕ} (h : writesIn lo hi op = true) (out : i < lo ∨ hi < i) : op.exec m i = m i := by
  cases op <;> simp only [writesIn,decide_eq_true_eq,Bool.false_eq_true] at h
  all_goals first | contradiction | exact Function.update_of_ne (by omega) ..

theorem band_frame {as : List Op} {i lo hi : ℕ} (m : Mem) (writes : as.all (writesIn lo hi))
    (out : i < lo ∨ hi < i) : micro as m i = m i := by
  induction as generalizing m with
  | nil => rfl
  | cons p ps ih =>
    have hp := Bool.and_eq_true_iff.mp writes
    exact (ih (p.exec m) hp.2).trans (op_in_band p hp.1 out)
private theorem prep_frame (m : Mem) (i : ℕ) (h : i < 32 ∨ 36 < i) : micro prepOps m i = m i  := WordScan.band_frame (as:=prepOps) m (lo:=32) (hi:=36) (by decide) h

private theorem prep_view (m : Mem) (hz : m 15=0) :
    micro prepOps m 32=m 64 ∧ micro prepOps m 33=m (m 66) ∧ micro prepOps m 34=m 65 ∧
    micro prepOps m 35=1 ∧ micro prepOps m 36=1  := by
  change m 64 + m 15 = m 64 ∧ m (m 66)=m (m 66) ∧ m 65 + m 15=m 65 ∧ 1=1 ∧ 1=1
  simp only [hz,Nat.add_zero,and_self]

private theorem prep_bounded {h : ℕ} (H : 2048 ≤ h) {m : Mem} (hm : Bounded h m) (hz : m 15=0) :
    Bounded h (micro prepOps m) := by
  obtain ⟨a,b,c,d,e⟩ := prep_view m hz
  intro i; by_cases hh : i < 32 ∨ 36 < i
  · rw [prep_frame m i hh];exact hm _
  · have : i=32 ∨ i=33 ∨ i=34 ∨ i=35 ∨ i=36 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl
    · exact a.le.trans (hm _)
    · exact b.le.trans (hm _)
    · exact c.le.trans (hm _)
    · exact d.le.trans ((by decide : 1≤2048).trans H)
    · exact e.le.trans ((by decide : 1≤2048).trans H)

private theorem put_frame (mode : Bool) (m : Mem) (i : ℕ) (ha : 4096 ≤ m 70)
    (hi : i ≠ 68) (hf : mode = false ∨ i ≠ m 70) : micro (putOps mode) m i = m i  := by
  cases mode with
  | false => rfl
  | true =>
    have hn : i ≠ m 70 := hf.resolve_left (by decide)
    let v := (Op.load 68 66).exec m
    change Function.update v (m 70) (v 68) i = m i
    rw [Function.update_of_ne hn]; exact Function.update_of_ne hi ..

private theorem put_at (m : Mem) (ha : 4096 ≤ m 70) : micro (putOps true) m (m 70)=m (m 66)  := by
  let v := (Op.load 68 66).exec m
  change Function.update v (m 70) (m (m 66)) (m 70) = _
  exact Function.update_self ..

private theorem put_bounded (mode : Bool) {m : Mem} {h : ℕ} (hm : Bounded h m) : Bounded h (micro (putOps mode) m)  := by
  intro i;cases mode with
  | false => exact hm i
  | true =>
    let v := (Op.load 68 66).exec m
    have hv : Bounded h v := fun i => by change Function.update m 68 (m (m 66)) i ≤ h; by_cases e : i=68; simpa [e] using hm (m 66);simpa [Function.update_of_ne e] using hm i
    change Function.update v (v 70) (v 68) i ≤ h
    by_cases e : i=v 70;simpa [e] using hv 68;simpa [Function.update_of_ne e] using hv i

private theorem bump_frame (m : Mem) (i : ℕ) (hi : i < 66 ∨ 72 < i) : micro bumpOps m i = m i  := WordScan.band_frame (as:=bumpOps) m (lo:=66) (hi:=72) (by decide) hi

private theorem bump_view (m : Mem) :
    micro bumpOps m 66 = m 66+1 ∧ micro bumpOps m 67 = m 67-1 ∧ micro bumpOps m 68=m 68 ∧
    micro bumpOps m 69 = m 69+m 36 ∧ micro bumpOps m 70=m 70+(1-m 36) ∧
    micro bumpOps m 71=1 ∧ micro bumpOps m 72=1-m 36  := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem bump_bounded {h : ℕ} (H : 2048 ≤ h) (m : Mem) (hm : Bounded h m)
    (ha : m 66 < h) (hb : m 69 < h) (hc : m 70 < h) (hd : m 36 ≤ 1) : Bounded h (micro bumpOps m) := by
  obtain ⟨a,b,c,d,e,f,g⟩ := bump_view m
  intro i;by_cases hh : i < 66 ∨ 72 < i
  · rw [bump_frame _ _ hh];exact hm _
  · have : i=66 ∨ i=67 ∨ i=68 ∨ i=69 ∨ i=70 ∨ i=71 ∨ i=72 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact a.le.trans ha
    · exact b.le.trans ((Nat.sub_le ..).trans (hm _))
    · exact c.le.trans (hm _)
    · exact d.le.trans ((Nat.add_le_add_left hd _).trans hb)
    · exact e.le.trans ((Nat.add_le_add_left (Nat.sub_le ..) _).trans hc)
    · exact f.le.trans ((by decide : 1≤2048).trans H)
    · exact g.le.trans ((Nat.sub_le ..).trans ((by decide : 1≤2048).trans H))

def innerCost (k h pc : ℕ) := k*iterBound h (pc+(linear prepOps).size)+exitBound h (pc+(linear prepOps).size)
def blockCost (k h pc : ℕ) := innerCost k h pc + 13*(h+1)*(3^5+3^2+3^6)

abbrev Effect (mode : Bool) (m w : Mem) (b : Bool) : Prop := Treg5
  (w 66=m 66+1)
  (w 67=m 67-1)
  (w 69=m 69+b.toNat)
  (w 70=m 70+(1-b.toNat))
  (mode = true → w (m 70) = m (m 66))
  (∀ i, clean i → (mode = false ∨ i ≠ m 70) → w i = m i)

theorem run_core (mode : Bool) (pc h : ℕ) (H : 4096 ≤ h) (m : Mem) (hm : Bounded h m)
    (z : m 15=0) (treg : m 41=1024) (ht : Table localHit m) (ha : 4096 ≤ m 70) (hb : m 70 ≤ m 66)
    (hx : m 66 < h) (hy : m 69 < h) :
    ∃ w, Bounded h w ∧ Effect mode m w (wordHit (m 64) (m (m 66)) (m 65)) ∧
      Runs (core mode) pc m w (blockCost (m 64) h pc) := by
  have hlarge : 2048 ≤ h := (by decide : 2048 ≤ 4096).trans H
  let v := micro prepOps m
  have vf (i : ℕ) (hi : i < 32 ∨ 36 < i) : v i=m i := prep_frame m i hi
  obtain ⟨s32,s33,s34,s35,s36⟩ := prep_view m z
  have Hv : Bounded h v := prep_bounded hlarge hm z
  obtain ⟨u,hfr,Hu,hbit,hu⟩ := charged_wordHit (pc+(linear prepOps).size) h hlarge (m 64) v Hv s32
    ((vf _ (by decide)).trans z) s35 s36 ((vf _ (by decide)).trans treg)
    (fun a ha b hb => (vf _ (Or.inr ((by decide : 36<1024).trans_le ((Nat.le_add_right ..).trans (Nat.le_add_right ..))))).trans (ht a ha b hb))
  change _ = (wordHit (m 64) (micro prepOps m 33) (micro prepOps m 34)).toNat at hbit
  rw [s33,s34] at hbit
  let b := wordHit (m 64) (m (m 66)) (m 65)
  have uf (i : ℕ) (hi : i < 32 ∨ 40 < i) : u i=m i := (hfr i hi).trans (vf _ (hi.imp_right ((by decide : 36 ≤ 40).trans_lt ·)))
  have u70 := uf 70 (by decide);have u66 := uf 66 (by decide)
  let q := micro (putOps mode) u
  have qf (i : ℕ) (hi : i ≠ 68) (ho : mode=false ∨ i ≠ m 70) : q i=u i := put_frame _ _ i (u70 ▸ ha) hi (by simpa only [u70] using ho)
  have q36 : q 36 = b.toNat := (qf _ (by decide) (Or.inr ((by decide : 36 < 4096).trans_le ha).ne)).trans hbit
  have qlow (i : ℕ) (hi : 40 < i) (hi' : i < 4096) (hn : i ≠ 68) : q i=m i :=
    (qf _ hn (Or.inr (hi'.trans_le ha).ne)).trans (uf _ (Or.inr hi))
  have q66 := qlow 66 (by decide) (by decide) (by decide); have q67 := qlow 67 (by decide) (by decide) (by decide)
  have q69 := qlow 69 (by decide) (by decide) (by decide); have q70 := qlow 70 (by decide) (by decide) (by decide)
  let w := micro bumpOps q
  obtain ⟨w66,w67,_,w69,w70,_,_⟩ := bump_view q
  have Hq : Bounded h q := put_bounded _ Hu
  refine ⟨w,bump_bounded hlarge q Hq (q66 ▸ hx) (q69 ▸ hy) (q70 ▸ hb.trans_lt hx) (by rw [q36];exact Bool.toNat_le _),?_,?_⟩
  · refine ⟨w66.trans (by rw [q66]),w67.trans (by rw [q67]),w69.trans (by rw [q69,q36]),w70.trans (by rw [q70,q36]),?_,?_⟩
    · rintro rfl
      have h := put_at u (by omega)
      rw [u70,u66,uf _ (Or.inr (by omega))] at h
      exact (bump_frame _ _ (Or.inr (by omega))).trans h
    · intro i hi ho
      exact (bump_frame q i hi.2).trans ((qf i (by obtain hh := hi.2;omega) ho).trans (uf i hi.1))
  · have h1 := linear_runs prepOps pc m
    have h3 := linear_runs (putOps mode) (pc+(linear prepOps).size+loop.size) u
    have h4 := linear_runs bumpOps (pc+(linear prepOps).size+loop.size+(linear (putOps mode)).size) q
    have L₁ := linear_pre_bound prepOps hm (fun p hp x hx => prepOps_literal_limit _ hp _ hx |>.trans H)
    have L₂ := linear_pre_bound (putOps mode) Hu (fun p hp x hx => (show ∀ p ∈ putOps mode, ∀ x ∈ literals p, x ≤ 4096 by cases mode <;> decide) _ hp _ hx |>.trans H)
    have L₃ := linear_pre_bound bumpOps Hq (fun p hp x hx => bumpOps_literal_limit _ hp _ hx |>.trans H)
    apply (seq_runs h1 (seq_runs hu (seq_runs h3 h4))).weaken
    change _ ≤ (m 64)*iterBound h _+exitBound h _ + _
    have h₃ : bumpOps.length=6 := rfl;have h₁ : prepOps.length=5 := rfl
    have h₂ : 3^(putOps mode).length ≤ 3^2 := by cases mode <;> decide
    have := L₂.trans (Nat.mul_le_mul_left _ h₂)
    rw [h₁] at L₁; rw [h₃] at L₃
    change linearCost prepOps m + (innerCost (m 64) h pc + (linearCost (putOps mode) u + linearCost bumpOps q)) ≤ _
    apply (Nat.add_le_add L₁ (Nat.add_le_add_left (Nat.add_le_add this L₃) _)).trans
    simp only [innerCost,Nat.mul_add];exact le_of_eq (by ac_rfl)

end TriangleCover.WordScan

namespace TriangleCover.WordScan
open TriangleRAM TriangleRAM.WordTest TriangleCover.Words MinrankTW



abbrev ScanEffect (mode : Bool) (k seed : ℕ) (xs : List ℕ) (m w : Mem) : Prop := Treg6
  (w 66=m 66+xs.length)
  (w 67=0)
  (w 69=m 69+scoreRows k seed xs)
  (w 70=m 70+(survivors k seed xs).length)
  (mode = true → Arr w (m 70) (survivors k seed xs))
  (∀ i, clean i → (mode=false ∨ i < m 70 ∨ m 66+xs.length ≤ i) → w i=m i)

def jBound (r dst h : ℕ) := 1+logLen r+logLen dst+(h+1)
private theorem jc_bound (r dst : ℕ) {m : Mem} {h : ℕ} (hm : Bounded h m) : jc r dst m ≤ jBound r dst h := by
  have hb := (logLen_num (m r)).trans (Nat.add_le_add_right (hm _) 1);unfold jc jBound;omega

def tick (mode : Bool) (pc h k : ℕ) := jBound 67 (pc+(scan mode).size) h + blockCost k h (pc+1) + jBound 15 pc h
def budget (mode : Bool) (pc h k rows : ℕ) := rows*tick mode pc h k+jBound 67 (pc+(scan mode).size) h



private theorem scan_clean {i : ℕ} (h : 1024 ≤ i) : clean i := ⟨Or.inr ((by decide : 40 < 1024).trans_le h),Or.inr ((by decide : 72 < 1024).trans_le h)⟩
private theorem lookup_bounds (a d : ℕ) (ha : a < 64) (hd : d < 16) : 1024 ≤ 1024+16*a+d ∧ 1024+16*a+d < 4096 := by omega
private theorem within_scan {a b s : ℕ} (h : a + (b+1) ≤ s) : a < s ∧ a+1+b ≤ s := by omega
private theorem drop_one {n : ℕ} : n+1-1 = n := rfl
theorem run_scan (mode : Bool) (pc h k seed : ℕ) (H : 4096 ≤ h) (xs : List ℕ) (m : Mem)
    (hm : Bounded h m) (z : m 15=0) (treg : m 41=1024) (ht : Table localHit m)
    (hk : m 64=k) (hs : m 65=seed) (hlen : m 67=xs.length) (ha : 4096 ≤ m 70) (hb : m 70 ≤ m 66)
    (hx : m 66+xs.length ≤ h) (hy : m 69+xs.length ≤ h) (hr : Arr m (m 66) xs) :
    ∃ w, Bounded h w ∧ ScanEffect mode k seed xs m w ∧ Runs (scan mode) pc m w (budget mode pc h k xs.length) := by
  induction xs generalizing m with
  | nil =>
    refine ⟨m,hm,⟨by simp,hlen,by simp [scoreRows],by simp [survivors],fun _ => trivial,fun _ _ _ => rfl⟩,?_⟩
    simpa [scan,budget] using (while_zero (b:=core mode) (pc:=pc) hlen).weaken (jc_bound 67 (pc+(scan mode).size) hm)
  | cons x xs ih =>
    obtain ⟨hrow,hrows⟩ := hr
    have hl : m 67 = xs.length+1 := hlen
    obtain ⟨hx1,hx2⟩ := within_scan (b:=xs.length) hx
    obtain ⟨hy1,hy2⟩ := within_scan (b:=xs.length) hy
    obtain ⟨v,hv,he,hrun⟩ := run_core mode (pc+1) h H m hm z treg ht ha hb hx1 hy1
    rw [hk,hs,hrow] at he
    rw [hk] at hrun
    let b := wordHit k x seed
    have hbit : b.toNat ≤ 1 := Bool.toNat_le b
    have wf (i : ℕ) (hi : clean i) (hj : i < 4096) : v i=m i := he.frame i hi (Or.inr (hj.trans_le ha).ne)
    have hf (a d : ℕ) (h₁ : a < 64) (h₂ : d < 16) : v (1024+16*a+d)=m (1024+16*a+d) :=
      let h := lookup_bounds a d h₁ h₂
      wf _ (scan_clean h.1) h.2
    have h15v : v 15=0 := (wf 15 (by decide) (by decide)).trans z
    have v66 := he.r66;have v67 := he.r67;have v69 := he.r69;have v70 := he.r70
    change v 69=m 69+b.toNat at v69;change v 70=m 70+(1-b.toNat) at v70
    have htail : Arr v (v 66) xs := by
      rw [v66];apply hrows.congr
      intro i hi _
      have hbig : m 70 < i := lt_of_le_of_lt hb hi
      exact he.frame i (scan_clean (((by decide : 1024 ≤ 4096).trans ha).trans hbig.le)) (Or.inr hbig.ne')
    have cut : m 70 ≤ v 70 := (Nat.le_add_right ..).trans_eq v70.symm
    have v7 : v 70 ≤ v 66 := by rw [v70,v66];exact Nat.add_le_add hb (Nat.sub_le ..)
    obtain ⟨w,hw,hwf,hrest⟩ := ih v hv h15v ((wf _ (by decide) (by decide)).trans treg)
      (fun a h₁ d h₂ => (hf a d h₁ h₂).trans (ht a h₁ d h₂)) ((wf _ (by decide) (by decide)).trans hk)
      ((wf _ (by decide) (by decide)).trans hs) (by rw [v67,hl,drop_one]) (ha.trans cut) v7
      (v66 ▸ hx2) ((Nat.add_le_add_right (v69.le.trans (Nat.add_le_add_left hbit _)) _).trans hy2) htail
    have h66 := hwf.r66;have h67 := hwf.r67;have h69 := hwf.r69;have h70 := hwf.r70
    have surv : survivors k seed (x::xs) = if b then survivors k seed xs else x::survivors k seed xs := by
      cases bb : wordHit k x seed <;> simp [survivors,List.filter_cons,b,bb]
    refine ⟨w,hw,⟨by rw [h66,v66,List.length_cons];ac_rfl,h67,?_,?_,?_,?_⟩,?_⟩
    · change w 69=m 69+(b.toNat+scoreRows k seed xs);rw [h69,v69,Nat.add_assoc]
    · rw [surv];cases bb : b <;> simp [bb] at v70 ⊢ <;> omega
    · intro hcompact;rw [surv];have ho := hwf.out hcompact
      cases bb : b with
      | true => simpa [bb] using (show Arr w (m 70) (survivors k seed xs) from by simpa [v70,bb] using ho)
      | false =>
        simp only [Bool.false_eq_true,if_false]
        constructor
        · have head := (he.saved hcompact).trans hrow
          apply Eq.trans _ head
          exact hwf.frame _ (scan_clean ((by decide : 1024 ≤ 4096).trans ha)) (Or.inr (Or.inl (by simp [v70,bb])))
        · simpa [v70,bb] using ho
    · intro i hi ho
      have adv : v 66+xs.length = m 66+(x::xs).length := by rw [v66,List.length_cons];ac_rfl
      have y := he.frame i hi (ho.imp_right (fun e => e.elim (·.ne) (fun E => (hb.trans_lt ((Nat.lt_add_of_pos_right (by simp : 0<(x::xs).length)).trans_le E)).ne')))
      refine (hwf.frame i hi ?_).trans y
      rcases ho with e|e|e
      · exact Or.inl e
      · exact Or.inr (Or.inl (e.trans_le cut))
      · exact Or.inr (Or.inr (adv ▸ e))
    · have run := while_step (r:=67) (b:=core mode) (pc:=pc) (show m 67 ≠ 0 by omega) h15v hrun hrest
      apply run.weaken
      have head := jc_bound 67 (pc+(scan mode).size) hm
      have back := jc_bound 15 pc hv
      change jc 67 (pc+(scan mode).size) m+blockCost k h (pc+1)+jc 15 pc v+budget mode pc h k xs.length ≤ _
      simp only [budget,tick,List.length_cons,Nat.succ_mul];omega

end TriangleCover.WordScan

namespace TriangleCover.WordScan
open TriangleRAM TriangleRAM.WordTest TriangleCover.Words



open TriangleSearchScale in
theorem budget_polynomial (mode : Bool) (pc h k rows : ℕ) :
    budget mode pc h k rows ≤ budget mode pc 0 1 1 * (h+1) * (k+1) * (rows+1) := by
  have Sh : budget mode pc h k rows ≤ budget mode pc 0 k rows * (h+1) :=
    (plus (left _ (plus (plus (plus (literal _ (Nat.succ_pos _)) (atom (Nat.le_refl _) (by decide))) (plus (plus (left _ (plus (plus (plus (literal _ (Nat.succ_pos _)) (atom (Nat.le_refl _) (by decide))) (right _ (left _ (atom (Nat.le_refl _) (by decide))))) (literal _ (Nat.succ_pos _)))) (plus (literal _ (Nat.succ_pos _)) (atom (Nat.le_refl _) (by decide)))) (right _ (left _ (atom (Nat.le_refl _) (by decide)))))) (plus (literal _ (Nat.succ_pos _)) (atom (Nat.le_refl _) (by decide))))) (plus (literal _ (Nat.succ_pos _)) (atom (Nat.le_refl _) (by decide))))
  have Sk : budget mode pc 0 k rows ≤ budget mode pc 0 1 rows * (k+1) :=
    (plus (left _ (plus (plus (literal _ (Nat.succ_pos _)) (plus (plus (right _ (atom (Nat.le_succ _) (by decide))) (literal _ (Nat.succ_pos _))) (literal _ (Nat.succ_pos _)))) (literal _ (Nat.succ_pos _)))) (literal _ (Nat.succ_pos _)))
  have Sr : budget mode pc 0 1 rows ≤ budget mode pc 0 1 1 * (rows+1) :=
    (plus (right _ (atom (Nat.le_succ _) (by decide))) (literal _ (Nat.succ_pos _)))
  calc
    _ ≤ budget mode pc 0 1 1 * (rows+1) * (k+1) * (h+1) := Sh.trans (Nat.mul_le_mul_right _ (Sk.trans (Nat.mul_le_mul_right _ Sr)))
    _ = _ := by ac_rfl

end TriangleCover.WordScan

namespace TriangleCover.WordScan
open TriangleRAM TriangleRAM.WordTest TriangleCover.Words



def initScan : List Op := [.add 66 73 15,.add 70 73 15,.add 67 74 15,.const 69 0]
private theorem initScan_literal_limit : ∀ p ∈ initScan, ∀ x ∈ literals p, x ≤ 4096 := by decide
def onArray (mode : Bool) : Cmd := .seq (linear initScan) (scan mode)
def arrayBudget (mode : Bool) (pc h k rows : ℕ) := 13*(h+1)*3^initScan.length + budget mode (pc+initScan.length) h k rows

private theorem init_frame (m : Mem) (i : ℕ) (hi : i < 66 ∨ 70 < i) : micro initScan m i=m i  := WordScan.band_frame (as:=initScan) m (lo:=66) (hi:=70) (by decide) hi
private theorem init_view (m : Mem) (z : m 15=0) : micro initScan m 66=m 73 ∧ micro initScan m 67=m 74 ∧
    micro initScan m 68=m 68 ∧ micro initScan m 69=0 ∧ micro initScan m 70=m 73  := by
  change m 73+m 15=m 73 ∧ m 74+m 15=m 74 ∧ m 68=m 68 ∧ 0=0 ∧ m 73+m 15=m 73
  simp only [z,Nat.add_zero,and_self]

theorem run_array (mode : Bool) (pc h : ℕ) (H : 4096 ≤ h) (xs : List ℕ) (m : Mem)
    (hm : Bounded h m) (z : m 15=0) (treg : m 41=1024) (ht : Table localHit m)
    (len : m 74=xs.length) (ha : 4096 ≤ m 73) (hx : m 73+xs.length ≤ h) (hr : Arr m (m 73) xs) :
    ∃ w, Bounded h w ∧ w 69 = scoreRows (m 64) (m 65) xs ∧ w 70=m 73+(survivors (m 64) (m 65) xs).length ∧
      (mode = true → Arr w (m 73) (survivors (m 64) (m 65) xs)) ∧
      (∀ i, clean i → (mode = false ∨ i < m 73 ∨ m 73+xs.length ≤ i) → w i=m i) ∧
      Runs (onArray mode) pc m w (arrayBudget mode pc h (m 64) xs.length) := by
  let v := micro initScan m
  obtain ⟨a,b,c,d,e⟩ := init_view m z
  change v 66=_ at a;change v 67=_ at b;change v 68=_ at c;change v 69=_ at d;change v 70=_ at e
  have vf (i : ℕ) (hi : i < 66 ∨ 70 < i) : v i=m i := init_frame m i hi
  have Hv : Bounded h v := by
    intro i;by_cases hh : i < 66 ∨ 70 < i
    · rw [vf _ hh];exact hm _
    · push Not at hh;obtain ⟨_,_⟩ := hh;interval_cases i <;> simp only [a,b,c,d,e] <;> first | exact hm _ | omega
  have vr : Arr v (v 66) xs := by rw [a];exact hr.congr (fun i hi _ => vf i (Or.inr (by (clear * - ha a e hi; omega) )))
  obtain ⟨w,Hw,res,run⟩ := run_scan mode (pc+initScan.length) h (m 64) (m 65) H xs v Hv
    ((vf _ (by decide)).trans z) ((vf _ (by decide)).trans treg) (fun j hj l hl => (vf _ (Or.inr (by (clear * - hj hl; omega) ))).trans (ht j hj l hl))
    (vf _ (by decide)) (vf _ (by decide)) (by (clear * - len b; omega) ) (by (clear * - ha a e; omega) ) (by (clear * - a e; omega) ) (by (clear * - len hx a b e; omega) ) (by (clear * - len ha hx a b d e; omega) ) vr
  refine ⟨w,Hw,by simpa only [d,Nat.zero_add] using res.r69,by simpa only [e] using res.r70,?_,?_,?_⟩
  · simpa only [e] using res.out
  · intro i hi ho
    exact (res.frame _ hi (by simpa only [e,a] using ho)).trans (vf i (by obtain hh := hi.2;omega))
  · have hI := linear_runs initScan pc m
    have hr' : Runs (scan mode) (pc+(linear initScan).size) v w (budget mode (pc+initScan.length) h (m 64) xs.length) := by simpa only [linear_size] using run
    apply (seq_runs hI hr').weaken
    apply Nat.add_le_add_right
    exact linear_pre_bound initScan hm (fun p hp x hx => initScan_literal_limit _ hp _ hx |>.trans H)
end TriangleCover.WordScan

namespace TriangleCover.Winner
open TriangleRAM TriangleRAM.WordTest MinrankTW TriangleCover.Words
open WordScan (Arr micro onArray arrayBudget)

def keep (x y : ℕ × ℕ) := if x.2 < y.2 then y else x

def joined (p : ℕ × ℕ) (o : Option (ℕ × ℕ)) := match o with
  | none => p | some q => keep p q

private theorem keep_assoc (p q r : ℕ × ℕ) : keep (keep p q) r = keep p (keep q r)  := by
  by_cases pq : p.2 < q.2 <;> by_cases qr : q.2 < r.2
  · simp only [keep,if_pos pq,if_pos qr,if_pos (pq.trans qr)]
  · simp only [keep,if_pos pq,if_neg qr]
  · simp only [keep,if_neg pq,if_pos qr]
  · simp only [keep,if_neg pq,if_neg qr, if_neg (not_lt.mpr ((not_lt.mp qr).trans (not_lt.mp pq)))]

private theorem joined_cons (f : ℕ → ℕ) (p : ℕ × ℕ) (c : ℕ) (cs : List ℕ) :
    joined (keep p (c,f c)) (Words.scan f cs) = joined p (Words.scan f (c::cs)) := by
  cases hh : Words.scan f cs with
  | none => simp [Words.scan,hh,joined]
  | some q =>
    obtain ⟨a,b⟩ := q
    calc
      _ = keep p (keep (c,f c) (a,b)) := keep_assoc ..
      _ = _ := by by_cases lt : f c < b <;> simp [Words.scan,hh,joined,keep,lt]

private theorem joined_init (f : ℕ → ℕ) (a : ℕ) (cs : List ℕ) :
    joined (a,0) (Words.scan f (a::cs)) = (Words.scan f (a::cs)).getD (0,0) := by
  rw [Words.scan]; cases hh : Words.scan f cs with
  | none => simp [joined,keep]; omega
  | some q =>
    obtain ⟨b,t⟩ := q; dsimp only
    split <;> rename_i h
    · have : 0 < t := by omega
      simp [joined,keep,this]
    · simp [joined,keep];omega

def startOps : List Op := [.load 124 120,.add 122 120 15,.add 123 121 15,.const 125 0]
def advanceOps : List Op := [.const 127 1,.add 122 122 127,.sub 123 123 127,.sub 126 69 125]
def replaceOps : List Op := [.add 124 65 15,.add 125 69 15]
def replaceIf : Cmd := .branch 126 .skip (linear replaceOps)
def inspectOne : Cmd := .seq (.op (.load 65 122)) (.seq (onArray false) (.seq (linear advanceOps) replaceIf))
def search : Cmd := .whileNZ 123 inspectOne
def findWinner : Cmd := .seq (linear startOps) (.seq search (.op (.add 65 124 15)))

abbrev clean (i : ℕ) := (i < 32 ∨ 40 < i) ∧ (i < 65 ∨ 72 < i) ∧ (i < 122 ∨ 129 < i)
private def lb (ops : List Op) (h : ℕ) := 13*(h+1)*3^ops.length
private def jb (r pc h : ℕ) := 1 + logLen r + logLen pc + (h+1)
private theorem jbound {m : Mem} {h : ℕ} (hm : Bounded h m) (r pc : ℕ) : jc r pc m ≤ jb r pc h := by
  have := (logLen_num (m r)).trans (Nat.add_le_add_right (hm _) 1); unfold jc jb;omega
private theorem lbound (as : List Op) (small : ∀ p ∈ as, ∀ x ∈ literals p, x ≤ 4096)
    {m : Mem} {h : ℕ} (hm : Bounded h m) (H : 4096 ≤ h) : linearCost as m ≤ lb as h :=
  linear_pre_bound as hm (fun p hp x hx => (small p hp x hx).trans H)

private def repBudget (pc h : ℕ) := jb 126 (pc+1+(linear replaceOps).size+1) h + lb replaceOps h + jb 15 (pc+replaceIf.size) h
private def doReplace (m : Mem) := if m 126=0 then m else micro replaceOps m

private theorem rep_view (m : Mem) (z : m 15=0) (sub : m 126=m 69-m 125) :
    (doReplace m 124,doReplace m 125) = keep (m 124,m 125) (m 65,m 69)  := by
  by_cases lt : m 125 < m 69
  · have ne : m 126 ≠ 0 := by rw [sub];omega
    simp only [doReplace,if_neg ne,keep,if_pos lt]; change (m 65+m 15,m 69+m 15)=(m 65,m 69);rw [z];rfl
  · have eq : m 126 = 0 := sub.trans (Nat.sub_eq_zero_of_le (not_lt.mp lt))
    simp only [doReplace,if_pos eq,keep,if_neg lt]
private theorem rep_frame (m : Mem) (i : ℕ) (hi : i ≠ 124) (hj : i ≠ 125) : doReplace m i=m i := by
  by_cases e : m 126=0 <;> simp [doReplace,e,micro,replaceOps,Function.update_apply,hi,hj]
private theorem rep_bounded {m : Mem} {h : ℕ} (hm : Bounded h m) (z : m 15=0) : Bounded h (doReplace m) := by
  intro i;by_cases hi : i=124 ∨ i=125
  · rcases hi with rfl|rfl <;> simp [doReplace,micro,replaceOps,Function.update_apply,z] <;> split_ifs <;> exact hm _
  · rw [rep_frame m i (by omega) (by omega)];exact hm _
private theorem rep_run (pc h : ℕ) (H : 4096 ≤ h) (m : Mem) (hm : Bounded h m) (z : m 15=0) :
    Runs replaceIf pc m (doReplace m) (repBudget pc h) := by
  by_cases e : m 126=0
  · simp only [doReplace,if_pos e]
    have hh := branch_zero (r:=126) (z:=Cmd.skip) (n:=linear replaceOps) e (skip_runs (pc+1+(linear replaceOps).size+1) m)
    exact hh.weaken (by have := jbound hm 126 (pc+1+(linear replaceOps).size+1); unfold repBudget; omega)
  · simp only [doReplace,if_neg e]
    let v := micro replaceOps m
    have hz : v 15 = 0 := by simp [v,micro,replaceOps,Function.update_apply,z]
    have hv := rep_bounded hm z;rw [doReplace,if_neg e] at hv
    have hh := branch_nonzero (r:=126) (z:=Cmd.skip) (n:=linear replaceOps) e hz (linear_runs replaceOps (pc+1) m)
    apply hh.weaken
    have := jbound hm 126 (pc+1+(linear replaceOps).size+1)
    have := lbound replaceOps (by decide) hm H
    have h3 : jc 15 (pc+replaceIf.size) v ≤ _ := jbound hv 15 (pc+replaceIf.size)
    change _ + _ + jc 15 (pc+replaceIf.size) v ≤ _;unfold repBudget;omega

private theorem adv_view (m : Mem) : micro advanceOps m 122=m 122+1 ∧ micro advanceOps m 123=m 123-1 ∧
    micro advanceOps m 126=m 69-m 125 ∧ micro advanceOps m 127=1  := ⟨rfl,rfl,rfl,rfl⟩
private theorem adv_frame (m : Mem) (i : ℕ) (a : i ≠ 122) (b : i ≠ 123) (c : i ≠ 126) (d : i ≠ 127) : micro advanceOps m i=m i := by
  simp [micro,advanceOps,Function.update_apply,a,b,c,d]
private theorem adv_bounded {m : Mem} {h : ℕ} (H : 4096 ≤ h) (hm : Bounded h m) (hp : m 122 < h) : Bounded h (micro advanceOps m) := by
  intro i;obtain ⟨a,b,c,d⟩ := adv_view m
  by_cases hi : i=122 ∨ i=123 ∨ i=126 ∨ i=127
  · rcases hi with rfl|rfl|rfl|rfl <;> first | rw [a];omega | rw [b];exact (Nat.sub_le ..).trans (hm _) | rw [c];exact (Nat.sub_le ..).trans (hm _) | rw [d];omega
  · rw [adv_frame m i (by omega) (by omega) (by omega) (by omega)];exact hm _

def oneBudget (pc h k rows : ℕ) :=
  13*(h+1) + arrayBudget false (pc+1) h k rows + lb advanceOps h + repBudget (pc+1+(onArray false).size+(linear advanceOps).size) h

abbrev Effect (k : ℕ) (xs : List ℕ) (m w : Mem) : Prop := Treg7
  (w 122=m 122+1)
  (w 123=m 123-1)
  ((w 124,w 125)=keep (m 124,m 125) (m (m 122),scoreRows k (m (m 122)) xs))
  (∀ i, clean i → w i=m i)

private theorem outside_regs {i : ℕ} (h : i < 122 ∨ 129 < i) :
    i≠124 ∧ i≠125 ∧ i≠122 ∧ i≠123 ∧ i≠126 ∧ i≠127 := by omega
private theorem large_clean {i : ℕ} (h : 1024 ≤ i) : clean i :=
    ⟨Or.inr ((by decide : 40<1024).trans_le h),Or.inr ((by decide : 72<1024).trans_le h),Or.inr ((by decide : 129<1024).trans_le h)⟩
private theorem run_one (pc h : ℕ) (H : 4096 ≤ h) (xs : List ℕ) (m : Mem)
    (hm : Bounded h m) (z : m 15=0) (treg : m 41=1024) (ht : Table localHit m)
    (len : m 74=xs.length) (ha : 4096 ≤ m 73) (hx : m 73+xs.length ≤ h) (hr : Arr m (m 73) xs) (hp : m 122 < h) :
    ∃ w, Bounded h w ∧ Effect (m 64) xs m w ∧ Runs inspectOne pc m w (oneBudget pc h (m 64) xs.length) := by
  let op := Op.load 65 122
  let t := op.exec m
  have tf (i : ℕ) (hi : i ≠ 65) : t i=m i := by simp [t,op,Function.update_apply,hi]
  have t65 : t 65=m (m 122) := by simp [t,op,Function.update_apply]
  have Ht : Bounded h t := by intro i;by_cases hi:i=65; subst i;rw [t65];exact hm _;rw [tf i hi];exact hm _
  have t64 := tf 64 (by decide);have t73 := tf 73 (by decide)
  obtain ⟨u,Hu,h69,_,_,uf0,hRun⟩ := WordScan.run_array false (pc+1) h H xs t Ht ((tf 15 (by decide)).trans z)
    ((tf 41 (by decide)).trans treg) (fun a a₁ b b₁ => (tf _ (by (clear * - a₁ b₁; omega) )).trans (ht a a₁ b b₁))
    ((tf 74 (by decide)).trans len) (by (clear * - ha t73; omega) ) (by (clear * - hx t73; omega) ) (by rw [t73];exact hr.congr (fun i hh _ => tf _ (by (clear * - ha t73 hh; omega) )))
  rw [t64,t65] at h69;rw [t64] at hRun
  have uf (i : ℕ) (hi : WordScan.clean i) (hi' : i ≠ 65) : u i=m i := (uf0 _ hi (Or.inl rfl)).trans (tf i hi')
  have u65 : u 65=m (m 122) := (uf0 65 (by decide) (Or.inl rfl)).trans t65
  have u122 := uf 122 (by decide) (by decide);have u123 := uf 123 (by decide) (by decide)
  let q := micro advanceOps u
  have qf (i : ℕ) (a : i ≠ 122) (b : i ≠ 123) (c : i ≠ 126) (d : i ≠ 127) : q i=u i := adv_frame u i a b c d
  obtain ⟨p',r',c',_⟩ := adv_view u
  have Hq : Bounded h q := adv_bounded H Hu (by (clear * - hp u122 p'; omega) )
  have qz := (qf 15 (by decide) (by decide) (by decide) (by decide)).trans ((uf 15 (by decide) (by decide)).trans z)
  have sub : q 126=q 69-q 125 := by rw [qf 69 (by decide) (by decide) (by decide) (by decide),qf 125 (by decide) (by decide) (by decide) (by decide)];exact c'
  refine ⟨doReplace q,rep_bounded Hq qz,⟨?_,?_,?_,?_⟩,?_⟩
  · exact (rep_frame q 122 (by decide) (by decide)).trans (p'.trans (congrArg (·+1) u122))
  · exact (rep_frame q 123 (by decide) (by decide)).trans (r'.trans (congrArg (·-1) u123))
  · rw [rep_view q qz sub,qf 124 (by decide) (by decide) (by decide) (by decide),qf 125 (by decide) (by decide) (by decide) (by decide),
      qf 65 (by decide) (by decide) (by decide) (by decide),qf 69 (by decide) (by decide) (by decide) (by decide),u65,h69,
      uf 124 (by decide) (by decide),uf 125 (by decide) (by decide)]
  · intro i hi;obtain ⟨h₁,h₂,h₃⟩ := hi
    obtain ⟨h4,h5,h2,h3,h6,h7⟩ := outside_regs h₃
    exact (rep_frame q i h4 h5).trans ((qf i h2 h3 h6 h7).trans
      (uf i ⟨h₁,h₂.imp_left (·.trans (by decide : 65<66))⟩ (h₂.elim (·.ne) (fun g => ((by decide : 65<72).trans g).ne'))))
  · have hlast := rep_run (pc+1+(onArray false).size+(linear advanceOps).size) h H q Hq qz
    apply (seq_runs (op_runs op pc m) (seq_runs hRun (seq_runs (linear_runs advanceOps _ u) hlast))).weaken
    have := (op_pre_bound (p:=op) hm (fun x hx => (show ∀ x ∈ literals op, x ≤ 4096 by decide) x hx |>.trans H)).1
    have := lbound advanceOps (by decide) Hu H
    unfold oneBudget;omega

end TriangleCover.Winner


namespace TriangleCover.Winner
open TriangleRAM TriangleRAM.WordTest MinrankTW TriangleCover.Words
open WordScan (Arr micro onArray)

def searchBudget (pc h k rows n : ℕ) := n*(jb 123 (pc+search.size) h + oneBudget (pc+1) h k rows + jb 15 pc h) + jb 123 (pc+search.size) h

private theorem run_search (pc h k : ℕ) (H : 4096 ≤ h) (xs cs : List ℕ) (m : Mem)
    (hm : Bounded h m) (z : m 15=0) (treg : m 41=1024) (ht : Table localHit m)
    (hk : m 64=k) (len : m 74=xs.length) (ha : 4096 ≤ m 73) (hx : m 73+xs.length ≤ h) (hr : Arr m (m 73) xs)
    (hc : m 123=cs.length) (hb : 4096 ≤ m 122) (hy : m 122+cs.length ≤ h) (hcand : Arr m (m 122) cs) :
    ∃ w, Bounded h w ∧ (∀ i, clean i → w i=m i) ∧
      (w 124,w 125) = joined (m 124,m 125) (Words.scan (fun s => scoreRows k s xs) cs) ∧
      Runs search pc m w (searchBudget pc h k xs.length cs.length) := by
  induction cs generalizing m with
  | nil =>
    refine ⟨m,hm,fun _ _ => rfl,rfl,?_⟩
    simpa [searchBudget,search] using (while_zero (b:=inspectOne) (pc:=pc) hc).weaken (jbound hm 123 (pc+search.size))
  | cons s cs ih =>
    obtain ⟨hc0,hct⟩ := hcand
    simp only [List.length_cons] at hy hc
    obtain ⟨v,Hv,ef,run⟩ := run_one (pc+1) h H xs m hm z treg ht len ha hx hr (by (clear * - hy; omega) )
    rw [hk] at ef run
    have f := ef.frame
    have k' := (f 64 (by decide)).trans hk
    have len' := (f 74 (by decide)).trans len
    have p73 := f 73 (by decide);have vp := ef.ptr;have vr := ef.remn
    have z' := (f 15 (by decide)).trans z
    have arrf (i : ℕ) (hi : 1024 ≤ i) : v i=m i := f i (large_clean hi)
    obtain ⟨w,Hw,wf,hb',hrest⟩ := ih v Hv z' ((f 41 (by decide)).trans treg)
      (fun a a₁ b b₁ => (arrf _ (WordScan.lookup_bounds a b a₁ b₁).1).trans (ht a a₁ b b₁)) k' len' (p73 ▸ ha) (p73 ▸ hx)
      (by rw [p73];exact hr.congr (fun i hi _ => arrf i ((by decide : 1024≤4096).trans (ha.trans hi)))) (by rw [vr,hc]; rfl) (vp ▸ hb.trans (Nat.le_succ _)) (vp ▸ (WordScan.within_scan (b:=cs.length) hy).2)
      (by rw [vp];exact hct.congr (fun i hi _ => arrf i ((by decide : 1024≤4096).trans (hb.trans (Nat.le_trans (Nat.le_succ _) hi)))))
    refine ⟨w,Hw,fun i hi => (wf i hi).trans (f i hi),?_,?_⟩
    · rw [hb',ef.best,hc0];exact joined_cons _ _ s cs
    · have hh := while_step (r:=123) (b:=inspectOne) (pc:=pc) (show m 123≠0 by omega) z' run hrest
      apply hh.weaken
      have := jbound hm 123 (pc+search.size);have := jbound Hv 15 pc
      change jc 123 (pc+search.size) m + oneBudget (pc+1) h k xs.length + jc 15 pc v + searchBudget pc h k xs.length cs.length ≤ _
      simp only [searchBudget,List.length_cons,Nat.succ_mul];omega

private theorem start_view (m : Mem) (z : m 15=0) : micro startOps m 122=m 120 ∧ micro startOps m 123=m 121 ∧
    micro startOps m 124=m (m 120) ∧ micro startOps m 125=0  := by
  change m 120+m 15=m 120 ∧ m 121+m 15=m 121 ∧ m (m 120)=m (m 120) ∧ 0=0
  simp only [z,Nat.add_zero,and_self]
private theorem start_frame (m : Mem) (i : ℕ) (hi : i < 122 ∨ 125 < i) : micro startOps m i=m i  := WordScan.band_frame (as:=startOps) m (lo:=122) (hi:=125) (by decide) hi
private theorem start_bounded (m : Mem) {h : ℕ} (hm : Bounded h m) (z : m 15=0) : Bounded h (micro startOps m) := by
  obtain ⟨a,b,c,d⟩ := start_view m z
  intro i;by_cases hi : i < 122 ∨ 125 < i
  · rw [start_frame m i hi];exact hm _
  · push Not at hi;obtain ⟨_,_⟩ := hi;interval_cases i <;> simp only [a,b,c,d] <;> first | exact hm _ | omega

def winnerBudget (pc h k rows cands : ℕ) :=
  lb startOps h + searchBudget (pc+(linear startOps).size) h k rows cands + 13*(h+1)

theorem run_winner (pc h : ℕ) (H : 4096 ≤ h) (xs : List ℕ) (m : Mem)
    (hm : Bounded h m) (z : m 15=0) (treg : m 41=1024) (ht : Table localHit m)
    (len : m 74=xs.length) (ha : 4096 ≤ m 73) (hx : m 73+xs.length ≤ h) (hr : Arr m (m 73) xs)
    (hc : m 121=(candidateWords (m 64)).length) (hb : 4096 ≤ m 120) (hy : m 120 + (candidateWords (m 64)).length ≤ h)
    (hcand : Arr m (m 120) (candidateWords (m 64))) :
    ∃ w, Bounded h w ∧ (∀ i, clean i → w i=m i) ∧ w 65=select (m 64) xs ∧
      Runs findWinner pc m w (winnerBudget pc h (m 64) xs.length (candidateWords (m 64)).length) := by
  let t := micro startOps m
  obtain ⟨a,b,c,d⟩ := start_view m z
  change t 122=_ at a;change t 123=_ at b;change t 124=_ at c;change t 125=_ at d
  have Ht : Bounded h t := start_bounded m hm z
  have tf (i : ℕ) (hi : i < 122 ∨ 125 < i) : t i=m i := start_frame m i hi
  have t15 := (tf 15 (by decide)).trans z;have t64 := tf 64 (by decide);have t73 := tf 73 (by decide)
  obtain ⟨v,Hv,vf,answer,run⟩ := run_search (pc+(linear startOps).size) h (m 64) H xs (candidateWords (m 64)) t Ht t15
    ((tf _ (by decide)).trans treg) (fun a ha b hb => (tf _ (Or.inr (by (clear * - ha hb; omega) ))).trans (ht a ha b hb)) t64
    ((tf 74 (by decide)).trans len) (t73 ▸ ha) (t73 ▸ hx) (by rw [t73];exact hr.congr (fun i hi _ => tf _ (Or.inr ((by decide : 125<4096).trans_le (ha.trans hi)))))
    (b.trans hc) (a ▸ hb) (a ▸ hy) (by rw [a];exact hcand.congr (fun i hi _ => tf _ (Or.inr ((by decide : 125<4096).trans_le (hb.trans hi)))))
  have answer' : v 124=select (m 64) xs := by
    unfold select
    rw [c,d] at answer
    cases hh : candidateWords (m 64) with
    | nil =>
      have hlen := candidateWords_len (m 64);rw [hh] at hlen
      have : 0 < (9:ℕ)^(m 64) := pow_pos (by decide) _
      simp only [List.length_nil] at hlen;omega
    | cons hd tl =>
      rw [hh] at answer hcand
      rw [hcand.1,joined_init] at answer
      exact congrArg Prod.fst answer
  let op := Op.add 65 124 15
  let w := op.exec v
  have vz := (vf _ (by decide : clean 15)).trans t15
  have w65 : w 65=v 124 := by simp [w,op,Function.update_apply,vz]
  have wf (i : ℕ) (hi : i ≠ 65) : w i=v i := by simp [w,op,Function.update_apply,hi]
  refine ⟨w,?_,?_,w65.trans answer',?_⟩
  · intro i;by_cases hi:i=65;subst i;rw [w65];exact Hv _;rw [wf i hi];exact Hv _
  · intro i hi; obtain ⟨h₁,h₂,h₃⟩ := hi; exact (wf i (by (clear * - h₂ h₃; omega) )).trans ((vf i ⟨h₁,h₂,h₃⟩).trans (tf i (by (clear * - h₃; omega) )))
  · have hrun := seq_runs (linear_runs startOps pc m) (seq_runs run (op_runs op _ v))
    apply hrun.weaken
    have := lbound startOps (by decide) hm H
    have := (op_pre_bound (p:=op) Hv (fun x hx => (show ∀ x ∈ literals op, x ≤ 4096 by decide) x hx |>.trans H)).1
    unfold winnerBudget;omega

end TriangleCover.Winner


namespace TriangleCover.Winner
open TriangleRAM TriangleRAM.WordTest TriangleCover.Words

def coefficient (pc : ℕ) := winnerBudget pc 1 1 1 1

open TriangleSearchScale in
theorem budget_polynomial (pc h k rows n : ℕ) (hk : k ≤ h) (hr : rows ≤ h) (hn : n ≤ h) :
    winnerBudget pc h k rows n ≤ coefficient pc * (h+1)^4 := by
  have Sh : winnerBudget pc h k rows n ≤ winnerBudget pc 1 k rows n * (h+1) :=
    (plus (plus (right _ (left _ (atom (Nat.le_refl _) (by decide)))) (plus (left _ (plus (plus (plus (literal _ (Nat.succ_pos _)) (atom (Nat.le_refl _) (by decide))) (plus (plus (plus (left _ (atom (Nat.le_refl _) (by decide))) (plus (right _ (left _ (atom (Nat.le_refl _) (by decide)))) (plus (left _ (plus (plus (plus (literal _ (Nat.succ_pos _)) (atom (Nat.le_refl _) (by decide))) (plus (plus (left _ (plus (plus (plus (literal _ (Nat.succ_pos _)) (atom (Nat.le_refl _) (by decide))) (right _ (left _ (atom (Nat.le_refl _) (by decide))))) (literal _ (Nat.succ_pos _)))) (plus (literal _ (Nat.succ_pos _)) (atom (Nat.le_refl _) (by decide)))) (right _ (left _ (atom (Nat.le_refl _) (by decide)))))) (plus (literal _ (Nat.succ_pos _)) (atom (Nat.le_refl _) (by decide))))) (plus (literal _ (Nat.succ_pos _)) (atom (Nat.le_refl _) (by decide)))))) (right _ (left _ (atom (Nat.le_refl _) (by decide))))) (plus (plus (plus (literal _ (Nat.succ_pos _)) (atom (Nat.le_refl _) (by decide))) (right _ (left _ (atom (Nat.le_refl _) (by decide))))) (plus (literal _ (Nat.succ_pos _)) (atom (Nat.le_refl _) (by decide)))))) (plus (literal _ (Nat.succ_pos _)) (atom (Nat.le_refl _) (by decide))))) (plus (literal _ (Nat.succ_pos _)) (atom (Nat.le_refl _) (by decide))))) (left _ (atom (Nat.le_refl _) (by decide))))
  have Sk : winnerBudget pc 1 k rows n ≤ winnerBudget pc 1 1 rows n * (h+1) :=
    (plus (plus (literal _ (Nat.succ_pos _)) (plus (left _ (plus (plus (literal _ (Nat.succ_pos _)) (plus (plus (plus (literal _ (Nat.succ_pos _)) (plus (literal _ (Nat.succ_pos _)) (plus (left _ (plus (plus (literal _ (Nat.succ_pos _)) (plus (plus (right _ (atom (Nat.le_succ_of_le hk) (by decide))) (literal _ (Nat.succ_pos _))) (literal _ (Nat.succ_pos _)))) (literal _ (Nat.succ_pos _)))) (literal _ (Nat.succ_pos _))))) (literal _ (Nat.succ_pos _))) (literal _ (Nat.succ_pos _)))) (literal _ (Nat.succ_pos _)))) (literal _ (Nat.succ_pos _)))) (literal _ (Nat.succ_pos _)))
  have Sr : winnerBudget pc 1 1 rows n ≤ winnerBudget pc 1 1 1 n * (h+1) :=
    (plus (plus (literal _ (Nat.succ_pos _)) (plus (left _ (plus (plus (literal _ (Nat.succ_pos _)) (plus (plus (plus (literal _ (Nat.succ_pos _)) (plus (literal _ (Nat.succ_pos _)) (plus (right _ (atom (Nat.le_succ_of_le hr) (by decide))) (literal _ (Nat.succ_pos _))))) (literal _ (Nat.succ_pos _))) (literal _ (Nat.succ_pos _)))) (literal _ (Nat.succ_pos _)))) (literal _ (Nat.succ_pos _)))) (literal _ (Nat.succ_pos _)))
  have Sn : winnerBudget pc 1 1 1 n ≤ winnerBudget pc 1 1 1 1 * (h+1) :=
    (plus (plus (literal _ (Nat.succ_pos _)) (plus (right _ (atom (Nat.le_succ_of_le hn) (by decide))) (literal _ (Nat.succ_pos _)))) (literal _ (Nat.succ_pos _)))
  calc
    _ ≤ winnerBudget pc 1 1 1 1 * (h+1) * (h+1) * (h+1) * (h+1) := Sh.trans (Nat.mul_le_mul_right _ (Sk.trans (Nat.mul_le_mul_right _ (Sr.trans (Nat.mul_le_mul_right _ Sn)))))
    _ = _ := by simp only [coefficient, pow_succ, pow_zero, one_mul, Nat.mul_assoc]

end TriangleCover.Winner


namespace TriangleCover.RoundDriver
open TriangleRAM TriangleRAM.WordTest TriangleCover.Words TriangleCover.WordScan MinrankTW

abbrev WinClean (i : ℕ) := clean i ∧ i ≠ 65 ∧ (i < 122 ∨ 129 < i)
abbrev Safe (i : ℕ) := WinClean i ∧ i ≠ 74 ∧ i ≠ 130 ∧ i ≠ 131 ∧ i ≠ 132

def finishOps : List Op := [.store 130 65,.const 132 1,.add 130 130 132,.sub 131 131 132,.sub 74 70 73]
def active (win : Cmd) := Cmd.seq win (.seq (onArray true) (linear finishOps))
def roundBody (win : Cmd) := Cmd.branch 74 (.op (.const 131 0)) (active win)
def driver (win : Cmd) := Cmd.whileNZ 131 (roundBody win)
def tick (win : Cmd) (pc h WB SB : ℕ) :=
  jBound 131 (pc+(driver win).size) h + jBound 74 (pc+1+1+(active win).size+1) h +
    WB + SB + 13*(h+1)*3^finishOps.length + jBound 15 (pc+1+(roundBody win).size) h + jBound 15 pc h

theorem jump_le (r dst : ℕ) {m : Mem} {h : ℕ} (hm : Bounded h m) : jc r dst m ≤ jBound r dst h := by
  have := (logLen_num (m r)).trans (Nat.add_le_add_right (hm _) 1); simp only [jc,jBound]; omega


abbrev Ready (p : Zone) (h : ℕ) (m : Mem) (xs : List ℕ) (o f : ℕ) : Prop := Treg9
  (Bounded h m)
  (m 15=0)
  (m 41=1024)
  (Table localHit m)
  (m 64=p.k)
  (m 73=p.rows)
  (m 74=xs.length)
  (m 120=p.candidates)
  (m 121=(candidateWords p.k).length)
  (m 130=o)
  (m 131=f)
  (Arr m p.candidates (candidateWords p.k))
  (Arr m p.rows xs)
  (4096 ≤ p.rows)
  (4096 ≤ p.candidates)
  (p.rows+xs.length ≤ o)
  (p.candidates+(candidateWords p.k).length ≤ o)
  (p.rows+xs.length ≤ p.candidates ∨ p.candidates+(candidateWords p.k).length ≤ p.rows)
  (o+f ≤ h)


def WinnerOK (p : Zone) (win : Cmd) (pc h capRows WB : ℕ) : Prop :=
  ∀ (xs : List ℕ) (m : Mem) (o f : ℕ), xs.length ≤ capRows → Ready p h m xs o f → xs ≠ [] →
  ∃ v, Bounded h v ∧ v 65 = select p.k xs ∧ (∀ i, WinClean i → v i=m i) ∧ Runs win pc m v WB

def RowFrame (p : Zone) (xs : List ℕ) (o num : ℕ) (m w : Mem) :=
  ∀ i, Safe i → (i < p.rows ∨ p.rows+xs.length ≤ i) → (i < o ∨ o+num ≤ i) → w i=m i

def tailMem (w : Mem) := micro finishOps w
private theorem tail_facts (w : Mem) (hl : 4096 ≤ w 130) :
    tailMem w (w 130)=w 65 ∧ tailMem w 130=w 130+1 ∧ tailMem w 131=w 131-1 ∧
    tailMem w 74=w 70-w 73 ∧ tailMem w 132=1 := by
  have far (i : ℕ) (h : i ≤ 132) : i ≠ w 130 := by omega
  have apart (i : ℕ) (h : i ≤ 132) : w 130 ≠ i := (far i h).symm
  simp [tailMem,micro,finishOps,Function.update_apply,far _ (by decide : 130 ≤ 132),
    far _ (by decide : 131 ≤ 132),far _ (by decide : 70 ≤ 132),far _ (by decide : 73 ≤ 132),
    apart _ (by decide : 130 ≤ 132),apart _ (by decide : 131 ≤ 132),apart _ (by decide : 74 ≤ 132),apart 132 (by rfl)]
private theorem tail_frame (w : Mem) (i : ℕ) (hf : i ≠ w 130) (ha : i ≠ 130) (hb : i ≠ 131)
    (hc : i ≠ 132) (hd : i ≠ 74) : tailMem w i=w i := by
  simp [tailMem,micro,finishOps,Function.update_apply,hf,ha,hb,hc,hd]
private theorem tail_bounded {w : Mem} {h : ℕ} (hm : Bounded h w) (hl : 4096 ≤ w 130) (hp : w 130 < h) :
    Bounded h (tailMem w) := by
  obtain ⟨here,out,fuel,rows,one⟩ := tail_facts w hl
  intro i;by_cases e : i=w 130; · rw [e,here];exact hm _
  by_cases a : i=130; · rw [a,out];omega
  by_cases b : i=131; · rw [b,fuel];exact (Nat.sub_le ..).trans (hm _)
  by_cases c : i=132; · rw [c,one];omega
  by_cases d : i=74; · rw [d,rows];exact (Nat.sub_le ..).trans (hm _)
  rw [tail_frame _ _ e a b c d];exact hm _

private theorem transport_ready {p : Zone} {h o f : ℕ} {m v : Mem} {xs : List ℕ}
    (r : Ready p h m xs o f) (hv : Bounded h v) (fr : ∀ i, WinClean i → i≠133 → v i=m i) : Ready p h v xs o f := by
  have hi := r.rlow; have hj := r.clow
  have big {i : ℕ} (H : 1024 ≤ i) : v i=m i := fr _ (by unfold WinClean clean;clear * - H;omega) (Ne.symm ((by decide : 133<1024).trans_le H).ne)
  have load := fun (i : ℕ) (lo : 4096 ≤ i) => big ((by decide : 1024≤4096).trans lo)
  exact { r with bound := hv, zero := (fr _ (by decide) (by decide)).trans r.zero, tableReg := (fr _ (by decide) (by decide)).trans r.tableReg,
                 table := fun a ha b hb => (big (WordScan.lookup_bounds _ _ ha hb).1).trans (r.table a ha b hb),
                 width := (fr _ (by decide) (by decide)).trans r.width, rb := (fr _ (by decide) (by decide)).trans r.rb,
                 count := (fr _ (by decide) (by decide)).trans r.count, cb := (fr _ (by decide) (by decide)).trans r.cb,
                 nc := (fr _ (by decide) (by decide)).trans r.nc, outReg := (fr _ (by decide) (by decide)).trans r.outReg,
                 fuelReg := (fr _ (by decide) (by decide)).trans r.fuelReg,
                 cand := r.cand.congr (fun i hl _ => load i (hj.trans hl)),
                 row := r.row.congr (fun i hl _ => load i (hi.trans hl)) }

abbrev StepResult (p : Zone) (h : ℕ) (m q : Mem) (xs : List ℕ) (o f : ℕ) : Prop := Treg10
  (Ready p h q (survivors p.k (select p.k xs) xs) (o+1) f)
  (q o = select p.k xs)
  (RowFrame p xs o 1 m q)

end TriangleCover.RoundDriver


namespace TriangleCover.RoundDriver
open TriangleRAM TriangleRAM.WordTest TriangleCover.Words TriangleCover.WordScan MinrankTW

private theorem heap_clean {i : ℕ} (h : 4096 ≤ i) : clean i := ⟨Or.inr ((by decide : 40 < 4096).trans_le h),Or.inr ((by decide : 72 < 4096).trans_le h)⟩
private theorem mid_clean {i : ℕ} (h : 1024 ≤ i) : clean i := ⟨Or.inr ((by decide : 40 < 1024).trans_le h),Or.inr ((by decide : 72 < 1024).trans_le h)⟩
private theorem tail_heap (w : Mem) {i : ℕ} (hi : 1024 ≤ i) (hp : i ≠ w 130) : tailMem w i = w i :=
  tail_frame _ _ hp ((by decide : 130<1024).trans_le hi).ne' ((by decide : 131<1024).trans_le hi).ne' ((by decide : 132<1024).trans_le hi).ne' ((by decide : 74<1024).trans_le hi).ne'
private theorem active_runs {p : Zone} {win : Cmd} {pc h capRows WB SB : ℕ}
    (H : 4096 ≤ h) (hw : WinnerOK p win pc h capRows WB)
    (hs : ∀ n ≤ capRows, arrayBudget true (pc+win.size) h p.k n ≤ SB)
    {m : Mem} {xs : List ℕ} {o f : ℕ} (r : Ready p h m xs o (f+1)) (hc : xs.length ≤ capRows) (hne : xs ≠ []) :
    ∃ q, StepResult p h m q xs o f ∧ Runs (active win) pc m q (WB+SB+13*(h+1)*3^finishOps.length) := by
  obtain ⟨v,hv,hseed,vf,vr⟩ := hw xs m o (f+1) hc r hne
  have rv := transport_ready r hv (fun i hi _ => vf i hi)
  let s := select p.k xs
  let ys := survivors p.k s xs
  have hsub : ys.length ≤ xs.length := List.length_filter_le ..
  have row := rv.row; rw [← rv.rb] at row
  have ca := r.cap; have ro := rv.rout; have co := rv.cout
  have rl := rv.rlow;have cl := rv.clow;have rb := rv.rb
  obtain ⟨w,bnd,_,hp,array,frame,run⟩ := run_array true (pc+win.size) h H xs v hv rv.zero rv.tableReg rv.table rv.count
    (by (clear * - rl rb; omega) ) (by (clear * - ca ro rb; omega) ) row
  rw [rv.width,hseed] at hp array
  change w 70=v 73+ys.length at hp
  have af : ∀ i, clean i → (i < p.rows ∨ p.rows+xs.length ≤ i) → w i=v i := by
    intro i hi ho;apply frame i hi;right; rwa [rb]
  have sf : ∀ i < 4096, clean i → w i=v i := fun i hi hclean => af i hclean (Or.inl (by (clear * - rl rb hi; omega) ))
  have w130 : w 130=o := (sf _ (by decide) (by decide)).trans rv.outReg
  have w131 : w 131=f+1 := (sf _ (by decide) (by decide)).trans rv.fuelReg
  have w73 : w 73=p.rows := (sf _ (by decide) (by decide)).trans rv.rb
  have w65 : w 65=s := (sf _ (by decide) (by decide)).trans hseed
  have hl : 4096 ≤ w 130 := rl.trans (((Nat.le_add_right ..).trans ro).trans_eq w130.symm)
  have Hb := tail_bounded bnd hl (w130 ▸ (show o < h by clear * - ca;omega))
  let q := tailMem w
  obtain ⟨twrite,tptr,tf,tr,tone⟩ := tail_facts w hl
  have qsmall : ∀ i < 1024, Safe i → q i = v i := by
    intro i hi hi'; obtain ⟨⟨c,_⟩,a,b,d,e⟩ := hi'
    exact (tail_frame _ _ (by (clear * - hl tptr hi; omega) ) b d e a).trans (sf _ (by (clear * - hi; omega) ) c)
  have qheap : ∀ i, 4096 ≤ i → i ≠ o → q i=w i := by
    intro i hi e;exact tail_heap w ((by decide : 1024≤4096).trans hi) (w130 ▸ e)
  have qac : Arr q p.candidates (candidateWords p.k) := by
    apply rv.cand.congr; intro i lo up
    exact (qheap i (cl.trans lo) (up.trans_le co).ne).trans (af i (heap_clean (cl.trans lo)) (rv.sep.elim (fun h => Or.inr (h.trans lo)) (fun h => Or.inl (up.trans_le h))))
  have qar : Arr q p.rows ys := by
    have ha : Arr w p.rows ys := by simpa only [rv.rb,ys,s] using array rfl
    exact ha.congr (fun i lo up => qheap i (rl.trans lo) (up.trans_le ((Nat.add_le_add_left hsub _).trans ro)).ne)
  have qt : Table localHit q := by
    intro a ha b hb
    let i := 1024+16*a+b
    have il : 1024 ≤ i := by dsimp [i];omega
    have iu : i < 4096 := by dsimp [i];omega
    exact (tail_heap w il (iu.trans_le hl).ne).trans ((sf i iu (mid_clean il)).trans (rv.table a ha b hb))
  have nr : Ready p h q ys (o+1) f := {
    bound := Hb
    zero := (qsmall _ (by decide) (by decide)).trans rv.zero
    tableReg := (qsmall _ (by decide) (by decide)).trans rv.tableReg
    table := qt
    width := (qsmall _ (by decide) (by decide)).trans rv.width
    rb := (qsmall _ (by decide) (by decide)).trans rv.rb
    count := tr.trans (by rw [hp,rb,w73,Nat.add_sub_cancel_left])
    cb := (qsmall _ (by decide) (by decide)).trans rv.cb
    nc := (qsmall _ (by decide) (by decide)).trans rv.nc
    outReg := tptr.trans (congrArg (·+1) w130)
    fuelReg := tf.trans (congrArg (·-1) w131)
    cand := qac
    row := qar
    rlow := rl
    clow := cl
    rout := ((Nat.add_le_add_left hsub _).trans ro).trans (Nat.le_succ _)
    cout := co.trans (Nat.le_succ _)
    sep := rv.sep.imp_left ((Nat.add_le_add_left hsub _).trans ·)
    cap := by clear * - ca;omega }
  have no : q o=s := by rw [←w130];exact twrite.trans w65
  have fr : RowFrame p xs o 1 m q := by
    intro i hsafe outside away
    have hf := tail_frame w i (by (clear * - w130 tptr away; omega) ) hsafe.2.2.1 hsafe.2.2.2.1 hsafe.2.2.2.2 hsafe.2.1
    exact hf.trans ((af i hsafe.1.1 outside).trans (vf i hsafe.1))
  have sa : Runs (onArray true) (pc+win.size) v w SB := run.weaken (by rw [rv.width];exact hs _ hc)
  have hb := linear_runs finishOps (pc+win.size+(onArray true).size) w
  have bb := linear_pre_bound finishOps bnd (fun op hop x hx => (show ∀ op ∈ finishOps, ∀ x ∈ literals op, x ≤ 4096 by decide) _ hop _ hx |>.trans H)
  exact ⟨q,⟨nr,no,fr⟩,by simpa only [active,q,tailMem,micro,Nat.add_assoc] using seq_runs vr (seq_runs sa (hb.weaken bb))⟩

end TriangleCover.RoundDriver


namespace TriangleCover.RoundDriver
open TriangleRAM TriangleRAM.WordTest TriangleCover.Words TriangleCover.WordScan MinrankTW

abbrev Result (p : Zone) (h : ℕ) (m w : Mem) (xs : List ℕ) (o f : ℕ) : Prop := Treg11
  (Bounded h w)
  (Arr w o (passes p.k f xs).1)
  (w 130=o+(passes p.k f xs).1.length)
  (w 131=0)
  (RowFrame p xs o (passes p.k f xs).1.length m w)

def totalCost (win : Cmd) (pc h WB SB f : ℕ) :=
  (f+1)*tick win pc h WB SB+jBound 131 (pc+(driver win).size) h

theorem run_driver (p : Zone) (win : Cmd) (pc h capRows WB SB : ℕ) (H : 4096 ≤ h)
    (hw : WinnerOK p win (pc+1+1) h capRows WB)
    (hs : ∀ n ≤ capRows, arrayBudget true (pc+1+1+win.size) h p.k n ≤ SB)
    (f : ℕ) (xs : List ℕ) (o : ℕ) (m : Mem) (r : Ready p h m xs o f) (hc : xs.length ≤ capRows) :
    ∃ w, Result p h m w xs o f ∧ Runs (driver win) pc m w (totalCost win pc h WB SB f) := by
  induction f generalizing xs o m with
  | zero =>
    refine ⟨m,⟨r.bound, by trivial,by simpa [passes] using r.outReg,r.fuelReg,fun _ _ _ _ => rfl⟩,?_⟩
    apply (while_zero (b:=roundBody win) (pc:=pc) r.fuelReg).weaken
    apply (jump_le _ _ r.bound).trans; dsimp only [totalCost,driver];omega
  | succ f ih =>
    have fnz : m 131 ≠ 0 := by rw [r.fuelReg];omega
    have hhead := jump_le 131 (pc+(driver win).size) r.bound
    have hbranch := jump_le 74 (pc+1+1+(active win).size+1) r.bound
    cases xs with
    | nil =>
      let w := Function.update m 131 0
      have wv : ∀ i, i≠131 → w i = m i := fun i hi => Function.update_of_ne hi ..
      have zw : w 131=0 := Function.update_self ..
      have wb : Bounded h w := by
        intro i;by_cases e : i=131
        · rw [e,zw];omega
        · rw [wv _ e];exact r.bound _
      have r15 : w 15=0 := (wv _ (by decide)).trans r.zero
      have hc0 := op_runs (.const 131 0) (pc+1+1+(active win).size+1) m
      have opB := (op_pre_bound (p:=.const 131 0) r.bound (by simp [literals];omega)).1
      have br := branch_zero (n:=active win) (pc:=pc+1) (show m 74=0 from r.count) (hc0.weaken opB)
      have back := while_step (pc:=pc) (b:=roundBody win) fnz r15 br (while_zero (b:=roundBody win) (pc:=pc) zw)
      refine ⟨w,⟨wb,by trivial,by simpa only [passes,List.length_nil,Nat.add_zero] using (wv _ (by decide)).trans r.outReg,zw,
        fun i hi _ _ => wv i hi.2.2.2.1⟩,back.weaken ?_⟩
      have last := jump_le 131 (pc+(driver win).size) wb;have jb := jump_le 15 pc wb
      have onepow : 1 ≤ 3^finishOps.length := one_le_pow₀ (by decide)
      have hop : 13*(h+1) ≤ 13*(h+1)*3^finishOps.length := Nat.le_mul_of_pos_right _ onepow
      have mono : tick win pc h WB SB ≤ (f+1+1)*tick win pc h WB SB := Nat.le_mul_of_pos_left _ (by (clear * - ; omega) )
      dsimp only [tick] at mono; dsimp only [totalCost,tick,driver,roundBody] at *;omega
    | cons x xs =>
      let ys := survivors p.k (select p.k (x::xs)) (x::xs)
      have ll : ys.length ≤ (x::xs).length := List.length_filter_le ..
      obtain ⟨q,ef,step⟩ := active_runs H hw hs r hc (by simp)
      obtain ⟨w,fin,sub⟩ := ih ys (o+1) q ef.ready (ll.trans hc)
      let tail := (passes p.k f ys).1
      have hit : (passes p.k (f+1) (x::xs)).1 = select p.k (x::xs) :: tail := rfl
      have h1 : w o=q o := fin.frame o (by have := r.rlow; have := r.rout;unfold Safe WinClean clean;omega)
        (Or.inr (by have := r.rout;omega)) (Or.inl (by (clear * - ; omega) ))
      have out : Arr w o (passes p.k (f+1) (x::xs)).1 := by rw [hit]; exact ⟨h1.trans ef.wrote,fin.output⟩
      have endp : w 130 = o+(passes p.k (f+1) (x::xs)).1.length := by
        have hh := fin.endPtr;rw [hit,List.length_cons];change w 130 = o+1+tail.length at hh;omega
      have fr : RowFrame p (x::xs) o (passes p.k (f+1) (x::xs)).1.length m w := by
        intro i hi hr ho
        have rr : i < p.rows ∨ p.rows+ys.length ≤ i := by omega
        rw [hit,List.length_cons] at ho
        have oth : i < o+1 ∨ o+1+tail.length ≤ i := by omega
        exact (fin.frame _ hi rr oth).trans (ef.frame _ hi hr (by (clear * - ho rr oth; omega) ))
      have br := branch_nonzero (z:=.op (.const 131 0)) (pc:=pc+1)
        (show m 74 ≠ 0 by rw [r.count];simp) ef.ready.zero step
      have wh := while_step (pc:=pc) (b:=roundBody win) fnz ef.ready.zero br sub
      refine ⟨w,⟨fin.bound,out,endp,fin.stopped,fr⟩,wh.weaken ?_⟩
      have j1 := jump_le 15 (pc+1+(roundBody win).size) ef.ready.bound
      have j2 := jump_le 15 pc ef.ready.bound
      unfold totalCost
      rw [show (f+1+1)*tick win pc h WB SB = (f+1)*tick win pc h WB SB + tick win pc h WB SB by ring]
      dsimp only [tick,driver,roundBody] at *;omega

end TriangleCover.RoundDriver


namespace TriangleCover.RoundDriver
open TriangleRAM TriangleRAM.WordTest TriangleCover.Words TriangleCover.WordScan MinrankTW

def scanCoeff (pc : ℕ) := 13*3^initScan.length + budget true (pc+initScan.length) 0 1 1

theorem scan_cost {pc h k n : ℕ} (hk : k ≤ h) (hn : n ≤ h) :
    arrayBudget true pc h k n ≤ scanCoeff pc * (h+1)^3 := by
  have ha := budget_polynomial true (pc+initScan.length) h k n
  have h' := (Nat.add_le_add_right hk 1); have h'' := (Nat.add_le_add_right hn 1)
  let c := budget true (pc+initScan.length) 0 1 1
  have hb : budget true (pc+initScan.length) h k n ≤ c*(h+1)*(h+1)*(h+1) := ha.trans (by gcongr)
  have hp : h+1 ≤ (h+1)^3 := by simpa only [pow_one] using Nat.pow_le_pow_right (Nat.succ_pos h) (by decide : 1 ≤ 3)
  unfold arrayBudget scanCoeff
  calc
    _ ≤ (13*3^initScan.length)*(h+1)^3 + c*(h+1)*(h+1)*(h+1) := add_le_add (by rw [Nat.mul_right_comm 13];exact Nat.mul_le_mul_left _ hp) hb
    _ = _ := by simp only [Nat.add_mul, pow_succ, pow_zero, one_mul, Nat.mul_assoc, c]


def overhead (win : Cmd) (pc : ℕ) := tick win pc 0 0 0 + jBound 131 (pc+(driver win).size) 0+10
private theorem j_lift (r dst h : ℕ) : jBound r dst h ≤ jBound r dst 0 * (h+1) := by
  exact TriangleSearchScale.plus (TriangleSearchScale.literal _ (Nat.succ_pos _)) (TriangleSearchScale.atom (le_refl _) (by decide))

private theorem extra_bound (c d h : ℕ) :
    c*(h+1)^2 + d*(h+1) ≤ (c+d+10)*(h+1)^2 := by
  rw [Nat.add_mul, Nat.add_mul]
  have hh : h+1 ≤ (h+1)^2 := by simpa only [pow_one] using Nat.pow_le_pow_right (Nat.succ_pos h) (by decide : 1 ≤ 2)
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left d hh) _).trans (Nat.le_add_right ..)
theorem cost_le (win : Cmd) (pc h WB SB f : ℕ) (hf : f ≤ h) :
    totalCost win pc h WB SB f ≤ overhead win pc*(h+1)^2 + (WB+SB)*(h+1) := by
  have j1 := j_lift 131 (pc+(driver win).size) h
  have j2 := j_lift 74 (pc+1+1+(active win).size+1) h
  have j3 := j_lift 15 (pc+1+(roundBody win).size) h
  have j4 := j_lift 15 pc h
  let c := tick win pc 0 0 0
  have ht : tick win pc h WB SB ≤ c*(h+1)+(WB+SB) := by
    have hh : tick win pc h 0 0 ≤ c*(h+1) := by
      dsimp only [c,tick,Nat.add_zero]
      apply TriangleSearchScale.plus _ j4
      apply TriangleSearchScale.plus _ j3
      refine TriangleSearchScale.plus (TriangleSearchScale.plus j1 j2) ?_
      exact TriangleSearchScale.right _ (TriangleSearchScale.left _ (TriangleSearchScale.atom (le_refl _) (by decide)))
    apply le_trans _ (Nat.add_le_add_right hh _)
    simp only [tick,Nat.add_zero];exact le_of_eq (by ac_rfl)
  calc
    _ ≤ (h+1)*(c*(h+1)+(WB+SB)) + jBound 131 (pc+(driver win).size) 0*(h+1) := Nat.add_le_add (Nat.mul_le_mul (by omega) ht) j1
    _ ≤ _ := by
      rw [Nat.mul_add,Nat.mul_comm (h+1) (WB+SB),Nat.add_right_comm,show (h+1)*(c*(h+1))=c*(h+1)^2 by rw [pow_two];ac_rfl]
      exact Nat.add_le_add_right (extra_bound c _ h) _

end TriangleCover.RoundDriver


namespace TriangleCover.RoundDriver
open TriangleRAM TriangleRAM.WordTest TriangleCover.Words TriangleCover.WordScan MinrankTW

def saveBase := Op.add 133 130 15
def setCount := Op.sub 134 130 133
def publish (win : Cmd) := Cmd.seq (.op saveBase) (.seq (driver win) (.op setCount))

theorem publish_table {win : Cmd} (p : Zone) (pc h WB : ℕ) (H : 4096 ≤ h)
    (hw : WinnerOK p win (pc+1+1+1) h h WB) (o : ℕ) (m : Mem)
    (r : Ready p h m (initialRows p.k) o (9^p.k*(18*p.k)+1)) :
    ∃ w, Bounded h w ∧ Arr w o (table p.k) ∧ w 133=o ∧ w 134=(table p.k).length ∧ w 130=o+(table p.k).length ∧
    (∀ i, Safe i → i ≠ 133 → i ≠ 134 → (i<p.rows ∨ p.rows+(initialRows p.k).length ≤ i) →
      (i<o ∨ o+(table p.k).length ≤ i) → w i=m i) ∧
    Runs (publish win) pc m w (13*(h+1) + totalCost win (pc+1) h WB (scanCoeff (pc+1+1+1+win.size)*(h+1)^3) (9^p.k*(18*p.k)+1) +13*(h+1)) := by
  let v := saveBase.exec m
  have vz (i : ℕ) (hi : i≠133) : v i=m i := by simp [v,saveBase,Function.update_apply,hi]
  have vb : v 133=o := by simp [v,saveBase,Function.update_apply,r.zero,r.outReg]
  have hcap := r.cap;have hr := r.rlow;have hc := r.clow;have rout := r.rout
  have hv : Bounded h v := by
    intro i;by_cases e:i=133
    · rw [e,vb];exact (Nat.le_add_right ..).trans hcap
    · rw [vz i e];exact r.bound _
  have rv := transport_ready r hv (fun i _ hi => vz i hi)
  have hk : p.k ≤ h := r.width ▸ r.bound 64
  obtain ⟨u,hu,run⟩ := run_driver p win (pc+1) h h WB _ H hw (fun n hn => scan_cost hk hn) _ _ _ v rv (by (clear * - hcap hr rout; omega) )
  have below : 133 < p.rows := (by decide : 133<4096).trans_le hr
  have belowOut : 133 < o := below.trans_le ((Nat.le_add_right ..).trans rout)
  have ub : u 133=o := (hu.frame 133 (by decide) (Or.inl below) (Or.inl belowOut)).trans vb
  let w := setCount.exec u
  have wz (i : ℕ) (hi : i≠134) : w i=u i := by simp [w,setCount,Function.update_apply,hi]
  have ue : u 130=o+(table p.k).length := hu.endPtr
  have wc : w 134=(table p.k).length := by simp [w,setCount,ue,ub]
  have bw : Bounded h w := by
    intro i;by_cases e:i=134
    · rw [e,wc];have := hu.bound 130; omega
    · rw [wz i e];exact hu.bound _
  have wb : Arr w o (table p.k) := hu.output.congr (fun i lo _ => wz i ((by decide : 134<4096).trans_le (hr.trans (((Nat.le_add_right ..).trans rout).trans lo))).ne')
  have b0 : saveBase.cost m ≤ 13*(h+1) := (op_pre_bound (p:=saveBase) r.bound (by simp [saveBase,literals];omega)).1
  have b1 : setCount.cost u ≤ 13*(h+1) := (op_pre_bound (p:=setCount) hu.bound (by simp [setCount,literals];omega)).1
  refine ⟨w,bw,wb,(wz _ (by decide)).trans ub,wc,(wz _ (by decide)).trans ue,?_,?_⟩
  · intro i hi h₁ h₂ a b; exact (wz _ h₂).trans ((hu.frame _ hi a b).trans (vz _ h₁))
  · have finish := (op_runs setCount (pc+1+(driver win).size) u).weaken b1
    simpa only [publish,Cmd.size,Nat.add_assoc,w,v] using seq_runs ((op_runs saveBase pc m).weaken b0) (seq_runs run finish)

end TriangleCover.RoundDriver


namespace TriangleCover.RoundDriver
open TriangleRAM TriangleRAM.WordTest TriangleCover.Words TriangleCover.WordScan

theorem concreteWinnerOK (p : Zone) (pc h capRows : ℕ) (H : 4096 ≤ h) :
    WinnerOK p Winner.findWinner pc h capRows (Winner.coefficient pc * (h+1)^4) := by
  intro xs m o f _ r _
  have ha : 4096 ≤ m 73 := r.rb ▸ r.rlow
  have hb : 4096 ≤ m 120 := r.cb ▸ r.clow
  have hout := r.cap
  have hrow : m 73+xs.length ≤ h := by rw [r.rb];exact r.rout.trans (by omega)
  have hcand : m 120+(candidateWords (m 64)).length ≤ h := by rw [r.cb,r.width];exact r.cout.trans (by (clear * - hout; omega) )
  obtain ⟨w,hw,hfr,hs,hex⟩ := Winner.run_winner pc h H xs m r.bound r.zero r.tableReg r.table r.count ha hrow
    (by rw [r.rb];exact r.row) (by rw [r.width];exact r.nc) hb hcand (by rw [r.cb,r.width];exact r.cand)
  refine ⟨w,hw,r.width ▸ hs,?_,hex.weaken (Winner.budget_polynomial pc h (m 64) xs.length _ (r.bound _) (by (clear * - ha hrow; omega) ) (by (clear * - hb hcand; omega) ))⟩
  intro i hi
  obtain ⟨⟨a,b⟩,c,d⟩ := hi
  exact hfr _ ⟨a,by omega,d⟩
end TriangleCover.RoundDriver


namespace TriangleCover.LocalBlock
open TriangleRAM TriangleRAM.WordTest TriangleCover.Words TriangleCover.WordScan TriangleCover.RoundDriver

def program := Cmd.seq TriangleLocal.prepare (publish Winner.findWinner)
def workEnd (b k : ℕ) := TriangleLocal.spaceEnd b k + TriangleLocal.fuel k

def kept (b k i : ℕ) := (i < 32 ∨ i = 140 ∨ i = 141 ∨ 144 < i) ∧
    (i < 1024 ∨ 2048 ≤ i) ∧ (i < b ∨ workEnd b k ≤ i)

def roundCharge (pc h k : ℕ) :=
  let u := pc+TriangleLocal.prepare.size
  let wb := Winner.coefficient (u+1+1+1)*(h+1)^4
  let sb := scanCoeff (u+1+1+1+Winner.findWinner.size)*(h+1)^3
  13*(h+1) + totalCost Winner.findWinner (u+1) h wb sb (TriangleLocal.fuel k)+13*(h+1)
def charge (pc h k : ℕ) := TriangleLocal.runCost pc h k + roundCharge pc h k

private theorem arr_of_holds (m : Mem) (a : ℕ) (xs : List ℕ) (hh : TrianglePrep.Holds m a xs) : Arr m a xs := by
  induction xs generalizing a with
  | nil => trivial
  | cons _ xs ih => have h := TrianglePrep.holds_cons.mp hh; exact ⟨h.1,ih _ h.2⟩

private theorem len_passes (k f : ℕ) (xs : List ℕ) : (passes k f xs).1.length ≤ f := by
  induction f generalizing xs with
  | zero => simp [passes]
  | succ f ih => cases xs with
    | nil => simp [passes]
    | cons x xs => simpa only [passes,List.length_cons,Nat.succ_le_succ_iff] using ih (survivors k (select k (x::xs)) (x::xs))



private theorem prep_preserves_zero (b k : ℕ) (hb : 4096 ≤ b) : TriangleLocal.Safe b k 15 := by
  unfold TriangleLocal.Safe; exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,Or.inl ((by decide : 15 < 4096).trans_le hb)⟩

private theorem kept_regs {b k i : ℕ} (h : kept b k i) :
    TriangleLocal.Safe b k i ∧ RoundDriver.Safe i ∧ i ≠ 133 ∧ i ≠ 134 := by
  obtain ⟨a,c,d⟩ := h
  have hb : i < b ∨ TriangleLocal.spaceEnd b k ≤ i := d.imp_right (fun hi => (Nat.le_add_right ..).trans hi)
  have hr : (i < 32 ∨ 41 < i) ∧ i ≠ 64 ∧ i ≠ 73 ∧ i ≠ 74 ∧ (i < 90 ∨ 99 < i) ∧
      i ≠ 120 ∧ i ≠ 121 ∧ i ≠ 130 ∧ i ≠ 131 ∧ (i < 142 ∨ 144 < i) ∧ RoundDriver.Safe i ∧ i ≠ 133 ∧ i ≠ 134 := by
    rcases a with z|e|e|z
    · unfold RoundDriver.Safe WinClean WordScan.clean;omega
    · subst i;decide
    · subst i;decide
    · unfold RoundDriver.Safe WinClean WordScan.clean;omega
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := hr
  exact ⟨⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,c,hb⟩,h11,h12⟩

theorem build_block (pc h k b : ℕ) (m : Mem) (hm : Bounded h m) (z : m 15=0) (hk : m 140=k) (hb : m 141=b)
    (hl : 4096 ≤ b) (hv : 16^k ≤ h) (heap : workEnd b k ≤ h)
    (hpc : pc+TriangleLocal.prepare.size ≤ h) (h18 : 18*9^k ≤ h) :
    ∃ w, Bounded h w ∧ b ≤ w 133 ∧ Arr w (w 133) (table k) ∧ w 134=(table k).length ∧ w 130=w 133+(table k).length ∧
      w 130 ≤ workEnd b k ∧ (∀ i, kept b k i → w i=m i) ∧ Runs program pc m w (charge pc h k) := by
  unfold workEnd at heap
  obtain ⟨v,bv,rv,fv,vr⟩ := TriangleLocal.prepares pc h k b m hm z hk hb hl hv ((Nat.le_add_right ..).trans heap) hpc h18 ((Nat.le_add_left ..).trans heap)
  let p : Zone := ⟨k,v 73,v 120⟩
  let f := TriangleLocal.fuel k
  have rr := rv.rowBase;have cc := rv.candLower;have oo := rv.outBase;have ee := rv.outBound
  have zeroV : v 15=0 := (fv _ (prep_preserves_zero b k hl)).trans z
  have bc : b ≤ v 120 := cc
  have cr : v 120 ≤ v 73 := (Nat.le_add_right ..).trans_eq rr.symm
  have lowOutput := cc.trans (cr.trans ((Nat.le_add_right ..).trans_eq oo.symm))
  have H : 4096 ≤ h := hl.trans (lowOutput.trans (ee.trans ((Nat.le_add_right ..).trans heap)))
  have r : RoundDriver.Ready p h v (initialRows k) (v 130) f := {
    bound := bv
    zero := zeroV
    tableReg := rv.tablePtr
    table := rv.table
    width := rv.width
    rb := rfl
    count := rv.rowCount
    cb := rfl
    nc := by simpa only [p,candidateWords_len] using rv.candCount
    outReg := rfl
    fuelReg := rv.fuelValue
    cand := arr_of_holds _ _ _ rv.candData
    row := arr_of_holds _ _ _ rv.rowData
    rlow := hl.trans (cc.trans cr)
    clow := hl.trans cc
    rout := oo.ge
    cout := by simp only [p,candidateWords_len];exact rr.ge.trans ((Nat.le_add_right ..).trans_eq oo.symm)
    sep := Or.inr (by simp only [p,candidateWords_len];exact rr.ge)
    cap := (Nat.add_le_add_right ee _).trans heap }
  let u := pc+TriangleLocal.prepare.size
  obtain ⟨w,bw,data,base,count,finalPtr,fr,run⟩ := publish_table p u h _ H (concreteWinnerOK p _ h h H) _ _ r
  change w 134=(table k).length at count
  change w 130=v 130+(table k).length at finalPtr
  have llen : (table k).length ≤ TriangleLocal.fuel k := len_passes ..
  refine ⟨w,bw,lowOutput.trans_eq base.symm,base.symm ▸ data,count,?_,?_,?_,seq_runs vr run⟩
  · rw [base];exact finalPtr
  · exact finalPtr.le.trans (Nat.add_le_add ee llen)
  · intro i hi
    obtain ⟨pre,post,h1,h2⟩ := kept_regs hi
    apply Eq.trans _ (fv i pre)
    apply fr i post h1 h2
    · exact hi.2.2.elim (fun h => Or.inl (h.trans_le (cc.trans cr))) (fun h => Or.inr (oo.ge.trans (ee.trans ((Nat.le_add_right ..).trans h))))
    · exact hi.2.2.elim (fun h => Or.inl (h.trans_le lowOutput)) (fun h => Or.inr ((Nat.add_le_add ee llen).trans h))

end TriangleCover.LocalBlock


namespace TriangleCover.LocalBlock
open TriangleRAM TriangleRAM.WordTest TriangleCover.RoundDriver


theorem polynomial_charge (pc : ℕ) : ∃ C d : ℕ, ∀ h k, pc≤h → k≤h → 9^k≤h → 64^k≤h → TriangleLocal.fuel k≤h →
    charge pc h k ≤ C*(h+1)^d := by
  obtain ⟨A,a,hA⟩ := TriangleLocal.prepare_cost_bound
  let u := pc+TriangleLocal.prepare.size
  let win := Winner.findWinner
  let b := Winner.coefficient (u+1+1+1)
  let s := scanCoeff (u+1+1+1+win.size)
  let c := overhead win (u+1)
  refine ⟨A+26+c+b+s,a+5,?_⟩
  intro h k hp hk h9 h64 hf
  let X := h+1
  have pos : 1 ≤ X := by dsimp only [X];omega
  have x1 : X ≤ X^(a+5) := by simpa only [pow_one] using Nat.pow_le_pow_right pos (show 1 ≤ a+5 by omega)
  have x2 : X^2 ≤ X^(a+5) := Nat.pow_le_pow_right pos (by (clear * - ; omega) )
  have x4 : X^4 ≤ X^(a+5) := Nat.pow_le_pow_right pos (by (clear * - ; omega) )
  have x5 : X^5 ≤ X^(a+5) := Nat.pow_le_pow_right pos (by (clear * - ; omega) )
  have xa : X^a ≤ X^(a+5) := Nat.pow_le_pow_right pos (by (clear * - ; omega) )
  have p := hA pc h k hp hk h9 h64
  have q := cost_le win (u+1) h (b*X^4) (s*X^3) (TriangleLocal.fuel k) hf
  change totalCost win (u+1) h (b*X^4) (s*X^3) (TriangleLocal.fuel k) ≤ c*X^2+(b*X^4+s*X^3)*X at q
  change TriangleLocal.runCost pc h k + (13*X + totalCost win (u+1) h (b*X^4) (s*X^3) (TriangleLocal.fuel k) + 13*X) ≤ _
  calc
    _ ≤ A*X^a + (13*X + (c*X^2+(b*X^4+s*X^3)*X) + 13*X) := Nat.add_le_add p (Nat.add_le_add_right (Nat.add_le_add_left q _) _)
    _ = A*X^a+26*X+c*X^2+b*X^5+s*X^4 := by ring
    _ ≤ A*X^(a+5)+26*X^(a+5)+c*X^(a+5)+b*X^(a+5)+s*X^(a+5) := by gcongr
    _ = _ := by dsimp only [X];ring

end TriangleCover.LocalBlock



namespace TriangleLocal.Pair
open TriangleRAM TriangleRAM.WordTest TriangleCover.Words MinrankTW
open TrianglePrep (Holds holds_congr)

def workEnd (b k : ℕ) := spaceEnd b k + fuel k
def blockFrame (b k i : ℕ) := (i < 32 ∨ i=140 ∨ i=141 ∨ 144 < i) ∧
    (i < 1024 ∨ 2048 ≤ i) ∧ (i < b ∨ workEnd b k ≤ i)

def switchOps : List Op := [.add 145 133 15,.add 146 134 15,.add 140 214 15,.add 141 130 15]
def runBoth (prog : Cmd) := prog.seq ((linear switchOps).seq prog)
def endPC (p : Cmd) (pc : ℕ) := pc+p.size+(linear switchOps).size



def Builds (prog : Cmd) (charge : ℕ → ℕ → ℕ → ℕ) := ∀ pc h k b (m : Mem),
    Bounded h m → m 15=0 → m 140=k → m 141=b → 4096 ≤ b → 16^k ≤ h → workEnd b k ≤ h →
    pc+prepare.size ≤ h → 18*9^k ≤ h →
    ∃ w, Bounded h w ∧ b ≤ w 133 ∧ Holds w (w 133) (table k) ∧ w 134=(table k).length ∧
      w 130=w 133+(table k).length ∧ w 130 ≤ workEnd b k ∧ (∀ i, blockFrame b k i → w i=m i) ∧
      Runs prog pc m w (charge pc h k)

private theorem switchSpec (m : Mem) (z : m 15=0) : let w := afterOps switchOps m
    w 145=m 133 ∧ w 146=m 134 ∧ w 140=m 214 ∧ w 141=m 130 ∧
    ∀ i, i≠145 → i≠146 → i≠140 → i≠141 → w i=m i := by
  dsimp only; simp [afterOps,switchOps,Function.update_apply,z];intro i a b c d;simp [a,b,c,d]

private theorem workspace_mono (b B k : ℕ) (h : b≤B) : workEnd b k ≤ workEnd B k := by
  unfold workEnd spaceEnd;gcongr

abbrev Tables (w : Mem) (k r b : ℕ) : Prop := Treg12
  (b ≤ w 145)
  (w 146=(table k).length)
  (Holds w (w 145) (table k))
  (w 145+(table k).length ≤ w 133)
  (w 134=(table r).length)
  (Holds w (w 133) (table r))
  (w 130=w 133+(table r).length)
  (w 130 ≤ workEnd (workEnd b k) r)



private theorem two_heap_safe {i : ℕ} (h : 4096 ≤ i) : 144 < i ∧ 2048 ≤ i ∧ i ≠ 145 ∧ i ≠ 146 ∧ i ≠ 140 ∧ i ≠ 141 := by omega
private theorem two_reg_safe {i : ℕ} (h : i < 32 ∨ 146 < i) :
    (i < 32 ∨ i=140 ∨ i=141 ∨ 144 < i) ∧ i ≠ 145 ∧ i ≠ 146 ∧ i ≠ 140 ∧ i ≠ 141 := by omega
theorem two_runs (prog : Cmd) (charge : ℕ → ℕ → ℕ → ℕ) (run : Builds prog charge)
    (pc h k r b : ℕ) (m : Mem) (hm : Bounded h m) (z : m 15=0) (hk : m 140=k) (hb : m 141=b) (hr : m 214=r)
    (lo : 4096 ≤ b) (p1 : 16^k ≤ h) (p2 : 16^r ≤ h) (space : workEnd (workEnd b k) r ≤ h)
    (pc1 : pc+prepare.size ≤ h) (pc2 : endPC prog pc+prepare.size ≤ h) (m1 : 18*9^k ≤ h) (m2 : 18*9^r ≤ h) :
    ∃ w, Bounded h w ∧ Tables w k r b ∧
      (∀ i, (i < 32 ∨ 146 < i) → (i < 1024 ∨ 2048 ≤ i) → (i < b ∨ workEnd (workEnd b k) r ≤ i) → w i=m i) ∧
      Runs (runBoth prog) pc m w (charge pc h k+(oneCost switchOps h+charge (endPC prog pc) h r)) := by
  have mend (a t : ℕ) : a ≤ workEnd a t := by
    unfold workEnd spaceEnd
    exact (((Nat.le_add_right a 1).trans (Nat.le_add_right _ (t*9^t))).trans (Nat.le_add_right _ (64^t))).trans (Nat.le_add_right _ (fuel t))
  have h1 := (mend (workEnd b k) r).trans space
  obtain ⟨v,bv,vb,vd,vc,ve,vh,vf,vR⟩ := run pc h k b m hm z hk hb lo p1 h1 pc1 m1
  have lowOld (i : ℕ) (I : i < 32 ∨ 144 < i) (J : i < 1024) := vf i ⟨by omega,Or.inl J,Or.inl (by (clear * - lo J; omega) )⟩
  have vz := (lowOld 15 (by decide) (by decide)).trans z;have vr := (lowOld 214 (by decide) (by decide)).trans hr
  let u := afterOps switchOps v
  obtain ⟨a,b',c,d,f⟩ := switchSpec v vz
  have bu : Bounded h u := by
    intro i;by_cases A : i=145;· subst i;rw [show u 145=v 133 from a];exact bv _
    by_cases B : i=146;· subst i;rw [show u 146=v 134 from b'];exact bv _
    by_cases C : i=140;· subst i;rw [show u 140=v 214 from c];exact bv _
    by_cases D : i=141;· subst i;rw [show u 141=v 130 from d];exact bv _
    exact (f _ A B C D).trans_le (bv _)
  have u0 : u 15=0 := (f 15 (by decide) (by decide) (by decide) (by decide)).trans vz
  have baseEnd : v 133 ≤ v 130 := (Nat.le_add_right _ _).trans_eq ve.symm
  have baseLow := vb.trans baseEnd
  have l2 : 4096 ≤ v 130 := lo.trans baseLow
  have top := workspace_mono _ _ r vh
  obtain ⟨w,bw,wb,wd,wc,we,wh,wf,wR⟩ := run (endPC prog pc) h r (v 130) u bu u0 (c.trans vr) d l2 p2 (top.trans space) pc2 m2
  have keepLow (i : ℕ) (I : 144 < i) (J : i < 1024) : w i = u i := wf i ⟨Or.inr (Or.inr (Or.inr I)),Or.inl J,Or.inl (J.trans_le ((by decide : 1024 ≤ 4096).trans l2))⟩
  have r145 : w 145 = v 133 := (keepLow _ (by decide) (by decide)).trans a
  refine ⟨w,bw,⟨r145 ▸ vb,(keepLow _ (by decide) (by decide)).trans (b'.trans vc),?_,?_,wc,wd,we,wh.trans top⟩,?_,?_⟩
  · rw [r145]; apply holds_congr (m:=v) _ vd
    intro i bot last
    obtain ⟨hi,hd,hf,hg,hw,hj⟩ := two_heap_safe (lo.trans (vb.trans bot))
    exact (wf i ⟨Or.inr (Or.inr (Or.inr hi)),Or.inr hd,Or.inl (last.trans_eq ve.symm)⟩).trans (f _ hf hg hw hj)
  · rw [r145,←ve];exact wb
  · intro i A B C
    have C1 : i<b ∨ workEnd b k ≤ i := C.imp_right fun E => (mend _ _).trans E
    have C2 : i < v 130 ∨ workEnd (v 130) r ≤ i := C.elim (fun E => Or.inl (E.trans_le baseLow)) (fun E => Or.inr (top.trans E))
    obtain ⟨keep,hf,hg,hw,hj⟩ := two_reg_safe A
    exact (wf _ ⟨keep,B,C2⟩).trans ((f _ hf hg hw hj).trans (vf _ ⟨keep,B,C1⟩))
  · have H := lo.trans ((mend b k).trans h1)
    have L := linear_pre_bound switchOps bv (fun op hp j hj => ((show ∀ op ∈ switchOps, ∀ j ∈ literals op, j ≤ 4096 by decide) _ hp _ hj).trans H)
    exact seq_runs vR (seq_runs ((linear_runs switchOps (pc+prog.size) v).weaken L) wR)
end TriangleLocal.Pair


namespace TriangleCover.LocalBlock
open TriangleCover.WordScan TriangleRAM TriangleRAM.WordTest TriangleCover.Words
private theorem holds_of_arr {m : Mem} {a : ℕ} {xs : List ℕ} (hx : Arr m a xs) : TrianglePrep.Holds m a xs := by
  induction xs generalizing a with
  | nil => exact TrianglePrep.holds_nil m a
  | cons x xs ih => exact TrianglePrep.holds_cons.mpr ⟨hx.1,ih hx.2⟩

theorem builds : TriangleLocal.Pair.Builds program charge := by
  intro pc h k b m hm z hk hb hl hv heap hpc h18
  obtain ⟨w,bw,bl,data,count,ptr,hi,frame,run⟩ := build_block pc h k b m hm z hk hb hl hv heap hpc h18
  exact ⟨w,bw,bl,holds_of_arr data,count,ptr,hi,frame,run⟩

abbrev pairProgram := TriangleLocal.Pair.runBoth program

def pairCharge (pc h k r : ℕ) := charge pc h k +
  (TriangleLocal.oneCost TriangleLocal.Pair.switchOps h+charge (TriangleLocal.Pair.endPC program pc) h r)

theorem pair_runs (pc h k r b : ℕ) (m : Mem) (hm : Bounded h m) (z : m 15=0) (hk : m 140=k) (hb : m 141=b) (hr : m 214=r)
    (lo : 4096 ≤ b) (p1 : 16^k ≤ h) (p2 : 16^r ≤ h) (space : workEnd (workEnd b k) r ≤ h)
    (pc1 : pc+TriangleLocal.prepare.size ≤ h) (pc2 : TriangleLocal.Pair.endPC program pc+TriangleLocal.prepare.size ≤ h)
    (m1 : 18*9^k ≤ h) (m2 : 18*9^r ≤ h) :
    ∃ w, Bounded h w ∧ TriangleLocal.Pair.Tables w k r b ∧
      (∀ i, (i < 32 ∨ 146 < i) → (i < 1024 ∨ 2048 ≤ i) → (i < b ∨ workEnd (workEnd b k) r ≤ i) → w i=m i) ∧
      Runs pairProgram pc m w (pairCharge pc h k r) :=
  TriangleLocal.Pair.two_runs program charge builds pc h k r b m hm z hk hb hr lo p1 p2 space pc1 pc2 m1 m2

end TriangleCover.LocalBlock

namespace TriangleLocal.Joint

def arenaEnd (b k : ℕ) := spaceEnd b k+fuel k

def cap (b pc pc₂ n : ℕ) := 2*high (2*high b pc n) pc₂ n

private theorem base_le_high (b pc n : ℕ) : b ≤ high b pc n := by
  unfold high
  exact (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)

abbrev WidthOK (pc h k : ℕ) : Prop := Treg13
  (pc+prepare.size ≤ h)
  (k ≤ h)
  (9^k ≤ h)
  (16^k ≤ h)
  (18*9^k ≤ h)
  (64^k ≤ h)
  (fuel k ≤ h)

private theorem width_ok_of (b pc n k : ℕ) (hw : k ≤ (n+2).size) {h : ℕ} (H : high b pc n ≤ h) : WidthOK pc h k := by
  obtain ⟨a,b0,c,d,e⟩ := high_ok hw b pc
  have r0 : 64^k ≤ spaceEnd b k := Nat.le_add_left _ _
  have r := r0.trans (b0.trans H)
  have k2 := Nat.le_of_lt (Nat.lt_two_pow_self (n:=k));have k64 : 2^k ≤ 64^k := Nat.pow_le_pow_left (by decide) _
  exact ⟨c.trans H,k2.trans (k64.trans r),(Nat.pow_le_pow_left (by decide : 9≤16) k).trans (a.trans H),a.trans H,d.trans H,r,e.trans H⟩


theorem cap_ok (b pc pc₂ n k r : ℕ) (hw : k ≤ (n+2).size) (hr : r ≤ (n+2).size) :
    WidthOK pc (cap b pc pc₂ n) k ∧ WidthOK pc₂ (cap b pc pc₂ n) r ∧
    arenaEnd (arenaEnd b k) r ≤ cap b pc pc₂ n := by
  let s := 2*high b pc n;let t := high s pc₂ n
  have hs : high b pc n ≤ s := by dsimp only [s];omega
  have ht : s ≤ t := base_le_high ..
  have hT : t ≤ cap b pc pc₂ n := by change t ≤ 2*t;omega
  refine ⟨width_ok_of b pc n k hw (hs.trans (ht.trans hT)),width_ok_of s pc₂ n r hr hT,?_⟩
  obtain ⟨_,a,_,_,f⟩ := high_ok hw b pc
  have end1 : arenaEnd b k ≤ s := by unfold arenaEnd;dsimp only [s];omega
  obtain ⟨_,g,_,_,v⟩ := high_ok hr s pc₂
  have end2 : arenaEnd s r ≤ 2*t := by unfold arenaEnd;dsimp only [t];omega
  apply le_trans _ end2;unfold arenaEnd spaceEnd;gcongr;exact end1



theorem cap_poly (b pc pc₂ : ℕ) : ∃ C : ℕ, ∀ n, cap b pc pc₂ n ≤ C*(n+1)^9 := by
  let S := prepare.size
  let A := 4*(b+pc+S+4096)+2*(pc₂+S+4096)
  refine ⟨A+132*4^9,fun n => ?_⟩
  let X := 2*(n+2)
  have Xle : X ≤ 4*(n+1) := by dsimp [X];omega
  have h9 : X^9 ≤ 4^9*(n+1)^9 := (Nat.pow_le_pow_left Xle 9).trans_eq (mul_pow ..)
  have H := Nat.mul_le_mul_left 132 h9
  have one : 1 ≤ (n+1)^9 := Nat.one_le_pow _ _ (by omega)
  have hA : A ≤ A*(n+1)^9 := Nat.le_mul_of_pos_right _ one
  have eqc : cap b pc pc₂ n=A+132*X^9 := by dsimp [cap,high,A,S,X];ring
  rw [eqc,Nat.add_mul];exact Nat.add_le_add hA (by simpa only [Nat.mul_assoc] using H)


theorem lift_cost (K d b pc pc₂ : ℕ) : ∃ C : ℕ, ∀ n, K*(cap b pc pc₂ n+1)^d ≤ C*(n+1)^(9*d) := by
  obtain ⟨A,hA⟩ := cap_poly b pc pc₂
  refine ⟨K*(A+1)^d,fun n => ?_⟩
  have one : 1 ≤ (n+1)^9 := Nat.one_le_pow _ _ (by omega)
  have B : cap b pc pc₂ n+1 ≤ (A+1)*(n+1)^9 := by rw [Nat.add_mul,one_mul]; exact Nat.add_le_add (hA n) one
  calc _ ≤ K*((A+1)*(n+1)^9)^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left B d)
       _ = _ := by rw [mul_pow,←pow_mul];ring
end TriangleLocal.Joint

namespace TriangleLocal.Joint
open TriangleRAM TriangleRAM.WordTest

def PolyBlockCharge (cost : ℕ → ℕ → ℕ → ℕ) := ∀ pc : ℕ, ∃ C d : ℕ, ∀ h k,
  pc ≤ h → k ≤ h → 9^k ≤ h → 64^k ≤ h → fuel k ≤ h → cost pc h k ≤ C*(h+1)^d



theorem pair_charge_poly (prog : Cmd) (cost : ℕ → ℕ → ℕ → ℕ) (poly : PolyBlockCharge cost) (b pc : ℕ) :
    ∃ C d : ℕ, ∀ n k r, k ≤ (n+2).size → r ≤ (n+2).size →
      let pc₂ := Pair.endPC prog pc; let h := cap b pc pc₂ n
      cost pc h k+(oneCost Pair.switchOps h+cost pc₂ h r) ≤ C*(n+1)^d := by
  let pc₂ := Pair.endPC prog pc
  let M := 13*3^Pair.switchOps.length
  obtain ⟨A,a,x⟩ := poly pc; obtain ⟨B,v,y⟩ := poly pc₂
  obtain ⟨A',FA⟩ := lift_cost A a b pc pc₂; obtain ⟨B',FB⟩ := lift_cost B v b pc pc₂
  obtain ⟨M',FM⟩ := lift_cost M 1 b pc pc₂
  let D := 9*a+9*v+9
  refine ⟨A'+M'+B',D,fun n k r hk hr => ?_⟩
  let h := cap b pc pc₂ n
  obtain ⟨j,k',_⟩ := cap_ok b pc pc₂ n k r hk hr
  have p₁ : pc ≤ h := (Nat.le_add_right _ _).trans j.pcok
  have p₂ : pc₂ ≤ h := (Nat.le_add_right _ _).trans k'.pcok
  have z₁ := (x h k p₁ j.kw j.p9 j.p64 j.fuelok).trans (FA n)
  have z₂ := (y h r p₂ k'.kw k'.p9 k'.p64 k'.fuelok).trans (FB n)
  have z₃ : oneCost Pair.switchOps h ≤ M'*(n+1)^9 := by
    calc _ = M*(h+1)^1 := by unfold oneCost M;ring
         _ ≤ _ := by simpa only [Nat.mul_one] using FM n
  have hpos : 1 ≤ n+1 := by omega
  have topA : (n+1)^(9*a) ≤ (n+1)^D := Nat.pow_le_pow_right hpos (by unfold D;omega)
  have topB : (n+1)^(9*v) ≤ (n+1)^D := Nat.pow_le_pow_right hpos (by unfold D;omega)
  have topM : (n+1)^9 ≤ (n+1)^D := Nat.pow_le_pow_right hpos (by unfold D;omega)
  change cost pc h k + (oneCost Pair.switchOps h + cost pc₂ h r) ≤ _
  calc _ ≤ A'*(n+1)^D + (M'*(n+1)^D + B'*(n+1)^D) := Nat.add_le_add (z₁.trans (Nat.mul_le_mul_left _ topA))
          (Nat.add_le_add (z₃.trans (Nat.mul_le_mul_left _ topM)) (z₂.trans (Nat.mul_le_mul_left _ topB)))
       _ = _ := by ring
end TriangleLocal.Joint


namespace TriangleEmit

abbrev Mem := ℕ → ℕ


def Span (m : Mem) (p : ℕ) : List ℕ → Prop
  | [] => True
  | a::as => m p = a ∧ Span m (p+1) as


def writeWords (m : Mem) (p : ℕ) : List ℕ → Mem
  | [] => m
  | a::as => writeWords (Function.update m p a) (p+1) as

theorem writeWords_append (m : Mem) (p : ℕ) (a b : List ℕ) :
    writeWords m p (a++b) = writeWords (writeWords m p a) (p+a.length) b := by
  induction a generalizing m p with
  | nil => simp [writeWords]
  | cons x xs ih => simpa [writeWords, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ih (Function.update m p x) (p+1)

theorem writeWords_frame {m : Mem} {p q : ℕ} {xs : List ℕ} (h : q < p ∨ p+xs.length ≤ q) :
    writeWords m p xs q = m q := by
  induction xs generalizing p m with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons] at h
    rw [writeWords, ih (p:=p+1) (by omega)]
    exact Function.update_of_ne (by omega) _ _

theorem span_ext {m m' : Mem} {p : ℕ} {xs : List ℕ} (h : Span m p xs)
    (he : ∀ i, p ≤ i → i < p+xs.length → m i=m' i) : Span m' p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons a as ih =>
    simp only [List.length_cons] at he
    exact ⟨(he p le_rfl (by omega)).symm.trans h.1, ih h.2 (fun i h1 h2 => he i (by omega) (by omega))⟩

theorem span_write_disjoint {m : Mem} {p q : ℕ} {xs ys : List ℕ} (h : Span m p xs)
    (disj : p+xs.length ≤ q ∨ q+ys.length ≤ p) : Span (writeWords m q ys) p xs := by
  apply span_ext h
  intro i hi hj
  exact (writeWords_frame (by omega)).symm

theorem writeWords_span (m : Mem) (p : ℕ) (xs : List ℕ) : Span (writeWords m p xs) p xs := by
  induction xs generalizing m p with
  | nil => trivial
  | cons a as ih =>
    exact ⟨by simp [writeWords, writeWords_frame (Or.inl (Nat.lt_succ_self p))], ih _ _⟩

theorem span_append (m : Mem) (p : ℕ) (xs ys : List ℕ) :
    Span m p (xs++ys) ↔ Span m p xs ∧ Span m (p+xs.length) ys := by
  induction xs generalizing p with
  | nil => simp [Span]
  | cons x xs ih =>
    simp [Span, ih, and_assoc, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

theorem writeWords_bound {m : Mem} {p B : ℕ} {xs : List ℕ} (hm : ∀ i, m i ≤ B) (hx : ∀ x ∈ xs, x ≤ B) :
    ∀ a, writeWords m p xs a ≤ B := by
  induction xs generalizing m p with
  | nil => exact hm
  | cons x xs ih =>
    exact ih (fun a => by by_cases h : a = p <;> simp [Function.update,h,hm,hx x List.mem_cons_self])
      (fun y hy => hx y (List.mem_cons_of_mem _ hy))

abbrev Row := List ℕ
abbrev Table := List Row

def pairRows (A B : Table) : Table := A.flatMap (fun a => B.map (a ++ ·))

theorem pairRows_count (A B : Table) : (pairRows A B).length = A.length * B.length := by
  induction A with
  | nil => simp [pairRows]
  | cons a A ih => simp [pairRows,Nat.succ_mul] at *; omega

def Uniform (w : ℕ) (T : Table) : Prop := ∀ x ∈ T, x.length = w

theorem table_words {A : Table} {w : ℕ} (h : Uniform w A) : A.flatten.length = w*A.length := by
  induction A with
  | nil => simp
  | cons a A ih =>
    have h' := h a List.mem_cons_self
    simpa [h',Nat.mul_succ, Nat.add_comm] using congrArg (fun n => n+w) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

theorem uniform_pair {A B : Table} {u v : ℕ} (ha : Uniform u A) (hb : Uniform v B) : Uniform (u+v) (pairRows A B) := by
  intro x hx
  obtain ⟨a, hA, b, hB, rfl⟩ := by simpa [pairRows] using hx
  simp [ha _ hA,hb _ hB]




def R.mem (r : R) (m : Mem) (a : ℕ) : ℕ := match a with
  | 2 => r.left | 3 => r.right | 4 => r.baseR | 5 => r.ptrL | 6 => r.widthL
  | 7 => r.src | 8 => r.ptrR | 9 => r.inner | 10 => r.todo | 11 => r.word
  | 12 => r.dst | 13 => 1 | 14 => r.widthR | 15 => 0 | _ => m a

theorem mem_data {r : R} {m : Mem} {a : ℕ} (ha : 16 ≤ a) : r.mem m a = m a := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [Nat.add_comm]; rfl

private theorem mem_ext16 {m w : Mem}
    (h0 : m 0 = w 0)
    (h1 : m 1 = w 1)
    (h2 : m 2 = w 2)
    (h3 : m 3 = w 3)
    (h4 : m 4 = w 4)
    (h5 : m 5 = w 5)
    (h6 : m 6 = w 6)
    (h7 : m 7 = w 7)
    (h8 : m 8 = w 8)
    (h9 : m 9 = w 9)
    (h10 : m 10 = w 10)
    (h11 : m 11 = w 11)
    (h12 : m 12 = w 12)
    (h13 : m 13 = w 13)
    (h14 : m 14 = w 14)
    (h15 : m 15 = w 15) (ht : ∀ j, m (j+16) = w (j+16)) : m = w := by
  funext x
  match x with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | 4 => exact h4
  | 5 => exact h5
  | 6 => exact h6
  | 7 => exact h7
  | 8 => exact h8
  | 9 => exact h9
  | 10 => exact h10
  | 11 => exact h11
  | 12 => exact h12
  | 13 => exact h13
  | 14 => exact h14
  | 15 => exact h15
  | j+16 => exact ht j

@[simp] theorem set_left (r : R) (m : Mem) (x : ℕ) : Function.update (r.mem m) 2 x = ({r with left := x}).mem m := by
  exact mem_ext16 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl)

@[simp] theorem set_right (r : R) (m : Mem) (x : ℕ) : Function.update (r.mem m) 3 x = ({r with right := x}).mem m := by
  exact mem_ext16 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl)

@[simp] theorem set_baseR (r : R) (m : Mem) (x : ℕ) : Function.update (r.mem m) 4 x = ({r with baseR := x}).mem m := by
  exact mem_ext16 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl)

@[simp] theorem set_ptrL (r : R) (m : Mem) (x : ℕ) : Function.update (r.mem m) 5 x = ({r with ptrL := x}).mem m := by
  exact mem_ext16 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl)

@[simp] theorem set_widthL (r : R) (m : Mem) (x : ℕ) : Function.update (r.mem m) 6 x = ({r with widthL := x}).mem m := by
  exact mem_ext16 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl)

@[simp] theorem set_src (r : R) (m : Mem) (x : ℕ) : Function.update (r.mem m) 7 x = ({r with src := x}).mem m := by
  exact mem_ext16 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl)

@[simp] theorem set_ptrR (r : R) (m : Mem) (x : ℕ) : Function.update (r.mem m) 8 x = ({r with ptrR := x}).mem m := by
  exact mem_ext16 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl)

@[simp] theorem set_inner (r : R) (m : Mem) (x : ℕ) : Function.update (r.mem m) 9 x = ({r with inner := x}).mem m := by
  exact mem_ext16 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl)

@[simp] theorem set_todo (r : R) (m : Mem) (x : ℕ) : Function.update (r.mem m) 10 x = ({r with todo := x}).mem m := by
  exact mem_ext16 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl)

@[simp] theorem set_word (r : R) (m : Mem) (x : ℕ) : Function.update (r.mem m) 11 x = ({r with word := x}).mem m := by
  exact mem_ext16 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl)

@[simp] theorem set_dst (r : R) (m : Mem) (x : ℕ) : Function.update (r.mem m) 12 x = ({r with dst := x}).mem m := by
  exact mem_ext16 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl)

@[simp] theorem set_widthR (r : R) (m : Mem) (x : ℕ) : Function.update (r.mem m) 14 x = ({r with widthR := x}).mem m := by
  exact mem_ext16 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl)

@[simp] theorem set_data (r : R) (m : Mem) (a x : ℕ) (ha : 16 ≤ a) :
    Function.update (r.mem m) a x = r.mem (Function.update m a x) := by
  funext b
  let z : 16 ≤ a := ha
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [Nat.add_comm 16 k] at *
  match b with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
  | j+16 => change _ = Function.update m (k+16) x (j+16); by_cases h : j+16 = k+16 <;> simp [Function.update,h,mem_data (by omega : 16 ≤ j+16)]

def RB (r : R) (N : ℕ) : Prop := r.left ≤ N ∧ r.right ≤ N ∧ r.baseR ≤ N ∧ r.ptrL ≤ N ∧ r.widthL ≤ N ∧ r.src ≤ N ∧ r.ptrR ≤ N ∧ r.inner ≤ N ∧ r.todo ≤ N ∧ r.word ≤ N ∧ r.dst ≤ N ∧ r.widthR ≤ N ∧ 1 ≤ N

@[simp] theorem reg2 (r : R) (m : Mem) : r.mem m 2 = r.left := rfl
@[simp] theorem reg3 (r : R) (m : Mem) : r.mem m 3 = r.right := rfl
@[simp] theorem reg4 (r : R) (m : Mem) : r.mem m 4 = r.baseR := rfl
@[simp] theorem reg5 (r : R) (m : Mem) : r.mem m 5 = r.ptrL := rfl
@[simp] theorem reg6 (r : R) (m : Mem) : r.mem m 6 = r.widthL := rfl
@[simp] theorem reg7 (r : R) (m : Mem) : r.mem m 7 = r.src := rfl
@[simp] theorem reg8 (r : R) (m : Mem) : r.mem m 8 = r.ptrR := rfl
@[simp] theorem reg9 (r : R) (m : Mem) : r.mem m 9 = r.inner := rfl
@[simp] theorem reg10 (r : R) (m : Mem) : r.mem m 10 = r.todo := rfl
@[simp] theorem reg11 (r : R) (m : Mem) : r.mem m 11 = r.word := rfl
@[simp] theorem reg12 (r : R) (m : Mem) : r.mem m 12 = r.dst := rfl
@[simp] theorem reg13 (r : R) (m : Mem) : r.mem m 13 = 1 := rfl
@[simp] theorem reg14 (r : R) (m : Mem) : r.mem m 14 = r.widthR := rfl
@[simp] theorem reg15 (r : R) (m : Mem) : r.mem m 15 = 0 := rfl

end TriangleEmit

namespace TriangleEmit
open TriangleRAM MinrankTW

def Good (m : Mem) (N : ℕ) : Prop := ∀ x, m x ≤ N
def charge (pc N : ℕ) : ℕ := 10 * (logLen (pc+2*N+64) + 1)
private theorem mono_log {x y : ℕ} (h : x ≤ y) : logLen x ≤ logLen y := Nat.succ_le_succ (Nat.size_le_size h)
private theorem mono_charge {a b N : ℕ} (h : a ≤ b) : charge a N ≤ charge b N := by
  unfold charge; gcongr; apply mono_log; omega


def Sim (s : Cmd) (m m' : Mem) (k N : ℕ) : Prop := ∀ pc, Runs s pc m m' (k*charge (pc+s.size) N)
private theorem sim_seq {a b m m' m'' k l N} (ha : Sim a m m' k N) (hb : Sim b m' m'' l N) :
    Sim (.seq a b) m m'' (k+l) N := by
  intro pc
  apply (seq_runs (ha pc) (hb (pc+a.size))).weaken
  simp only [Cmd.size, Nat.add_mul, Nat.add_assoc]
  have hx := mono_charge (N:=N) (a:=pc+a.size) (b:=pc+(a.size+b.size)) (by omega)
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hx) _
private theorem jc_le (i a pc N : ℕ) (m : Mem) (hi : i ≤ 15) (ha : a ≤ pc) (hv : m i ≤ N) :
    jc i a m ≤ charge pc N := by
  unfold jc charge
  have H (x : ℕ) (h : x ≤ pc+2*N+64) := mono_log h
  have := H _ (show i ≤ _ by omega); have := H _ (show a ≤ _ by omega); have := H _ (show m i ≤ _ by omega)
  omega
private theorem sim_done {i b m N} (hi : i ≤ 15) (h : m i = 0) : Sim (.whileNZ i b) m m 1 N := by
  intro pc; rw [one_mul]; apply (while_zero h).weaken; exact jc_le _ _ _ _ _ hi le_rfl (by omega)
private theorem sim_again {i b m m' m'' k l N} (hi : i ≤ 15) (h : m i ≠ 0) (hv : m i ≤ N) (hz : m' 15 = 0)
    (hb : Sim b m m' k N) (hr : Sim (.whileNZ i b) m' m'' l N) : Sim (.whileNZ i b) m m'' (2+k+l) N := by
  intro pc; apply (while_step h hz (hb (pc+1)) (hr pc)).weaken
  let finish := pc + (Cmd.whileNZ i b).size
  have hpc : pc+1+b.size ≤ finish := by dsimp [finish, Cmd.size]; omega
  have h1 := jc_le i finish finish N m hi le_rfl hv
  have h2 := jc_le 15 pc finish N m' le_rfl (by (clear * - ; omega) ) (by (clear * - hz; omega) )
  have hh := Nat.mul_le_mul_left k (mono_charge (N:=N) hpc)
  change jc i finish m + k*charge (pc+1+b.size) N + jc 15 pc m' + l*charge finish N ≤ (2+k+l)*charge finish N
  rw [Nat.add_mul,Nat.add_mul]; omega

def small : Op → Prop
  | .const i c => i ≤ 16 ∧ c ≤ 16
  | .add i j k | .sub i j k => i ≤ 16 ∧ j ≤ 16 ∧ k ≤ 16
  | .load i j | .store i j | .half i j => i ≤ 16 ∧ j ≤ 16

private theorem sim_op (op : Op) {m N} (hs : small op) (hg : Good m N) : Sim (.op op) m (op.exec m) 1 N := by
  intro pc; apply (op_runs _ _ _).weaken
  simp only [one_mul, charge, Cmd.size]
  let X := pc+1+2*N+64
  have L : ∀ x ≤ X, logLen x ≤ logLen X := fun _ h => mono_log h
  have M (x) := L (m x) (show m x ≤ X by dsimp [X]; have := hg x; omega)
  have S {x : ℕ} (h : x ≤ 16) := L x (show x ≤ X by dsimp [X]; omega)
  have A (j k) := L (m j+m k) (show _ ≤ X by dsimp [X]; have := hg j; have := hg k; omega)
  have D (j k) := L (m j-m k) (show _ ≤ X by dsimp [X]; have := hg j; omega)
  have H (j) := L (m j/2) (show _ ≤ X by dsimp [X]; have := hg j; omega)
  cases op with
  | const i j => have := S hs.1; have := S hs.2; change 1+logLen i+logLen j ≤ 10*(logLen X+1); omega
  | add i j k => have := S hs.1; have := S hs.2.1; have := S hs.2.2; change 1+logLen i+logLen j+logLen k+logLen (m j)+logLen (m k)+logLen (m j+m k) ≤ 10*(logLen X+1); have := M j; have := M k; have := A j k; omega
  | sub i j k => have := S hs.1; have := S hs.2.1; have := S hs.2.2; change 1+logLen i+logLen j+logLen k+logLen (m j)+logLen (m k)+logLen (m j-m k) ≤ 10*(logLen X+1); have := M j; have := M k; have := D j k; omega
  | half i j => have := S hs.1; have := S hs.2; change 1+logLen i+logLen j+logLen (m j)+logLen (m j/2) ≤ 10*(logLen X+1); have := M j; have := H j; omega
  | load i j => have := S hs.1; have := S hs.2; change 1+logLen i+logLen j+logLen (m j)+logLen (m (m j)) ≤ 10*(logLen X+1); have := M j; have := M (m j); omega
  | store i j => have := S hs.1; have := S hs.2; change 1+logLen i+logLen j+logLen (m i)+logLen (m j) ≤ 10*(logLen X+1); have := M i; have := M j; omega

private theorem good_regs {m r N} (hg : Good m N) (hr : RB r N) : Good (r.mem m) N := by
  intro i
  match i with
  | 0 => exact hg 0
  | 1 => exact hg 1
  | 2 => exact hr.1
  | 3 => exact hr.2.1
  | 4 => exact hr.2.2.1
  | 5 => exact hr.2.2.2.1
  | 6 => exact hr.2.2.2.2.1
  | 7 => exact hr.2.2.2.2.2.1
  | 8 => exact hr.2.2.2.2.2.2.1
  | 9 => exact hr.2.2.2.2.2.2.2.1
  | 10 => exact hr.2.2.2.2.2.2.2.2.1
  | 11 => exact hr.2.2.2.2.2.2.2.2.2.1
  | 12 => exact hr.2.2.2.2.2.2.2.2.2.2.1
  | 13 => exact hr.2.2.2.2.2.2.2.2.2.2.2.2
  | 14 => exact hr.2.2.2.2.2.2.2.2.2.2.2.1
  | 15 => exact Nat.zero_le _
  | _+16 => exact hg _

private theorem good_upd {m : Mem} {N a x : ℕ} (hg : Good m N) (hx : x ≤ N) : Good (Function.update m a x) N := by
  intro j; by_cases he : j=a <;> simp [he,Function.update,hx,hg j]

private theorem sim_to (op : Op) {m dest N} (hs : small op) (good : Good m N) (e : op.exec m = dest) : Sim (.op op) m dest 1 N := e ▸ sim_op op hs good

attribute [local irreducible] Sim

private theorem op_loadW {r : R} {m : Mem} {N : ℕ} (hg : Good m N) (hr : RB r N) (hs : 16 ≤ r.src) :
    Sim (.op (.load 11 7)) (r.mem m) ({r with word := m r.src}.mem m) 1 N := by
  apply sim_to (.load 11 7) (by dsimp only [small]; decide) (good_regs hg hr)
  change (Function.update (r.mem m) 11 ((r.mem m) (r.src))) = _; rw [mem_data hs]; exact set_word _ _ _
private theorem op_incSrc {r : R} {m : Mem} {N : ℕ} (hg : Good m N) (hr : RB r N)  :
    Sim (.op (.add 7 7 13)) (r.mem m) ({r with src := r.src+1}.mem m) 1 N := by
  apply sim_to (.add 7 7 13) (by dsimp only [small]; decide) (good_regs hg hr)
  exact set_src _ _ _
private theorem op_incDst {r : R} {m : Mem} {N : ℕ} (hg : Good m N) (hr : RB r N)  :
    Sim (.op (.add 12 12 13)) (r.mem m) ({r with dst := r.dst+1}.mem m) 1 N := by
  apply sim_to (.add 12 12 13) (by dsimp only [small]; decide) (good_regs hg hr)
  exact set_dst _ _ _
private theorem op_decTodo {r : R} {m : Mem} {N : ℕ} (hg : Good m N) (hr : RB r N)  :
    Sim (.op (.sub 10 10 13)) (r.mem m) ({r with todo := r.todo-1}.mem m) 1 N := by
  apply sim_to (.sub 10 10 13) (by dsimp only [small]; decide) (good_regs hg hr)
  exact set_todo _ _ _
private theorem op_fromL {r : R} {m : Mem} {N : ℕ} (hg : Good m N) (hr : RB r N)  :
    Sim (.op (.add 7 5 15)) (r.mem m) ({r with src := r.ptrL}.mem m) 1 N := by
  apply sim_to (.add 7 5 15) (by dsimp only [small]; decide) (good_regs hg hr)
  exact set_src _ _ _
private theorem op_fromR {r : R} {m : Mem} {N : ℕ} (hg : Good m N) (hr : RB r N)  :
    Sim (.op (.add 7 8 15)) (r.mem m) ({r with src := r.ptrR}.mem m) 1 N := by
  apply sim_to (.add 7 8 15) (by dsimp only [small]; decide) (good_regs hg hr)
  exact set_src _ _ _
private theorem op_widthL {r : R} {m : Mem} {N : ℕ} (hg : Good m N) (hr : RB r N)  :
    Sim (.op (.add 10 6 15)) (r.mem m) ({r with todo := r.widthL}.mem m) 1 N := by
  apply sim_to (.add 10 6 15) (by dsimp only [small]; decide) (good_regs hg hr)
  exact set_todo _ _ _
private theorem op_widthR {r : R} {m : Mem} {N : ℕ} (hg : Good m N) (hr : RB r N)  :
    Sim (.op (.add 10 14 15)) (r.mem m) ({r with todo := r.widthR}.mem m) 1 N := by
  apply sim_to (.add 10 14 15) (by dsimp only [small]; decide) (good_regs hg hr)
  exact set_todo _ _ _
private theorem op_nextR {r : R} {m : Mem} {N : ℕ} (hg : Good m N) (hr : RB r N)  :
    Sim (.op (.add 8 8 14)) (r.mem m) ({r with ptrR := r.ptrR+r.widthR}.mem m) 1 N := by
  apply sim_to (.add 8 8 14) (by dsimp only [small]; decide) (good_regs hg hr)
  exact set_ptrR _ _ _
private theorem op_decInner {r : R} {m : Mem} {N : ℕ} (hg : Good m N) (hr : RB r N)  :
    Sim (.op (.sub 9 9 13)) (r.mem m) ({r with inner := r.inner-1}.mem m) 1 N := by
  apply sim_to (.sub 9 9 13) (by dsimp only [small]; decide) (good_regs hg hr)
  exact set_inner _ _ _
private theorem op_nextL {r : R} {m : Mem} {N : ℕ} (hg : Good m N) (hr : RB r N)  :
    Sim (.op (.add 5 5 6)) (r.mem m) ({r with ptrL := r.ptrL+r.widthL}.mem m) 1 N := by
  apply sim_to (.add 5 5 6) (by dsimp only [small]; decide) (good_regs hg hr)
  exact set_ptrL _ _ _
private theorem op_decLeft {r : R} {m : Mem} {N : ℕ} (hg : Good m N) (hr : RB r N)  :
    Sim (.op (.sub 2 2 13)) (r.mem m) ({r with left := r.left-1}.mem m) 1 N := by
  apply sim_to (.sub 2 2 13) (by dsimp only [small]; decide) (good_regs hg hr)
  exact set_left _ _ _
private theorem op_initR {r : R} {m : Mem} {N : ℕ} (hg : Good m N) (hr : RB r N)  :
    Sim (.op (.add 8 4 15)) (r.mem m) ({r with ptrR := r.baseR}.mem m) 1 N := by
  apply sim_to (.add 8 4 15) (by dsimp only [small]; decide) (good_regs hg hr)
  exact set_ptrR _ _ _
private theorem op_initI {r : R} {m : Mem} {N : ℕ} (hg : Good m N) (hr : RB r N)  :
    Sim (.op (.add 9 3 15)) (r.mem m) ({r with inner := r.right}.mem m) 1 N := by
  apply sim_to (.add 9 3 15) (by dsimp only [small]; decide) (good_regs hg hr)
  exact set_inner _ _ _
private theorem op_storeW {r : R} {m : Mem} {N : ℕ} (hg : Good m N) (hr : RB r N) (hs : 16 ≤ r.dst) :
    Sim (.op (.store 12 11)) (r.mem m) (r.mem (Function.update m r.dst r.word)) 1 N := by
  apply sim_to (.store 12 11) (by dsimp only [small]; decide) (good_regs hg hr)
  exact set_data _ _ _ _ hs



private theorem rb_write_ptrL {r : R} {x N : ℕ} (hr : RB r N) (hx : x ≤ N) : RB {r with ptrL := x} N :=
  ⟨hr.1,hr.2.1,hr.2.2.1,hx,hr.2.2.2.2.1,hr.2.2.2.2.2.1,hr.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.2.2.2.2⟩
private theorem rb_write_left {r : R} {x N : ℕ} (hr : RB r N) (hx : x ≤ N) : RB {r with left := x} N :=
  ⟨hx,hr.2.1,hr.2.2.1,hr.2.2.2.1,hr.2.2.2.2.1,hr.2.2.2.2.2.1,hr.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.2.2.2.2⟩
private theorem rb_write_src {r : R} {x N : ℕ} (hr : RB r N) (hx : x ≤ N) : RB {r with src := x} N :=
  ⟨hr.1,hr.2.1,hr.2.2.1,hr.2.2.2.1,hr.2.2.2.2.1,hx,hr.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.2.2.2.2⟩
private theorem rb_write_dst {r : R} {x N : ℕ} (hr : RB r N) (hx : x ≤ N) : RB {r with dst := x} N :=
  ⟨hr.1,hr.2.1,hr.2.2.1,hr.2.2.2.1,hr.2.2.2.2.1,hr.2.2.2.2.2.1,hr.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.2.1,hx,hr.2.2.2.2.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.2.2.2.2⟩
private theorem rb_write_word {r : R} {x N : ℕ} (hr : RB r N) (hx : x ≤ N) : RB {r with word := x} N :=
  ⟨hr.1,hr.2.1,hr.2.2.1,hr.2.2.2.1,hr.2.2.2.2.1,hr.2.2.2.2.2.1,hr.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.1,hx,hr.2.2.2.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.2.2.2.2⟩
private theorem rb_write_ptrR {r : R} {x N : ℕ} (hr : RB r N) (hx : x ≤ N) : RB {r with ptrR := x} N :=
  ⟨hr.1,hr.2.1,hr.2.2.1,hr.2.2.2.1,hr.2.2.2.2.1,hr.2.2.2.2.2.1,hx,hr.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.2.2.2.2⟩
private theorem rb_write_inner {r : R} {x N : ℕ} (hr : RB r N) (hx : x ≤ N) : RB {r with inner := x} N :=
  ⟨hr.1,hr.2.1,hr.2.2.1,hr.2.2.2.1,hr.2.2.2.2.1,hr.2.2.2.2.2.1,hr.2.2.2.2.2.2.1,hx,hr.2.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.2.2.2.2⟩

def copyBody : Cmd := Cmd.seq (.op (.load 11 7)) (Cmd.seq (.op (.store 12 11)) (Cmd.seq (.op (.add 7 7 13)) (Cmd.seq (.op (.add 12 12 13)) (.op (.sub 10 10 13)))))
def copyLoop := Cmd.whileNZ 10 copyBody

def advanced (r : R) (a : ℕ) : R := {r with src := r.src+1, dst := r.dst+1, todo := r.todo-1, word := a}
private theorem copy_body {r : R} {m : Mem} {N a : ℕ} (hg : Good m N) (hr : RB r N)
    (hs : 16 ≤ r.src) (hd : 16 ≤ r.dst) (hsN : r.src < N) (hdN : r.dst < N) (hv : m r.src = a) :
    Sim copyBody (r.mem m) ((advanced r a).mem (Function.update m r.dst a)) 5 N := by
  have ha : a ≤ N := hv ▸ hg _
  have hg' := good_upd (a:=r.dst) hg ha
  let r1 := {r with word := a}
  let r2 := {r1 with src := r.src+1}
  let r3 := {r2 with dst := r.dst+1}
  have hr1 : RB r1 N := rb_write_word hr ha
  have hr2 : RB r2 N := rb_write_src hr1 hsN
  have hr3 : RB r3 N := rb_write_dst hr2 hdN
  have h := op_loadW hg hr hs; rw [hv] at h
  exact sim_seq h (sim_seq (op_storeW hg hr1 hd) (sim_seq (op_incSrc hg' hr1)
    (sim_seq (op_incDst hg' hr2) (op_decTodo hg' hr3))))

def copied (r : R) (xs : List ℕ) : R :=
  {r with src := r.src+xs.length, dst := r.dst+xs.length, todo := 0, word := xs.foldl (fun _ x => x) r.word}
private theorem fold_le {xs : List ℕ} {a N : ℕ} (h : a ≤ N) (hh : ∀ x ∈ xs, x ≤ N) :
    xs.foldl (fun _ x => x) a ≤ N := by
  induction xs generalizing a with
  | nil => exact h
  | cons x xs ih => exact ih (hh _ List.mem_cons_self) (fun _ hy => hh _ (List.mem_cons_of_mem _ hy))
private theorem span_bound {m : Mem} {p N : ℕ} {xs : List ℕ} (hm : Good m N) (hs : Span m p xs) : ∀ x ∈ xs, x ≤ N := by
  induction xs generalizing p with
  | nil => simp
  | cons x xs ih =>
    intro y hy; rcases List.mem_cons.mp hy with rfl|hy
    · exact hs.1 ▸ hm _
    · exact ih hs.2 _ hy

theorem copy_run {r : R} {m : Mem} {N : ℕ} {xs : List ℕ} (hg : Good m N) (hr : RB r N)
    (hs : 16 ≤ r.src) (hd : 16 ≤ r.dst) (hsN : r.src+xs.length ≤ N) (hdN : r.dst+xs.length ≤ N)
    (hne : r.dst+xs.length ≤ r.src ∨ r.src+xs.length ≤ r.dst) (ht : r.todo = xs.length)
    (hspan : Span m r.src xs) :
    Sim copyLoop (r.mem m) ((copied r xs).mem (writeWords m r.dst xs)) (7*xs.length+1) N := by
  induction xs generalizing r m with
  | nil =>
    have hz : r.todo = 0 := ht
    have e : copied r [] = r := congrArg (fun k => {r with todo := k}) hz.symm
    rw [e]; exact sim_done (by decide) hz
  | cons a xs ih =>
    have hword := hspan.1
    have ha : a ≤ N := hword ▸ hg _
    simp only [List.length_cons] at hsN hdN hne ht ⊢
    let r' := advanced r a
    let m' := Function.update m r.dst a
    have htail : Span m' (r.src+1) xs := by
      apply span_ext hspan.2
      intro i hi hj; exact (Function.update_of_ne (by (clear * - hne ht hi hj; omega)  : i ≠ r.dst) _ _).symm
    have hb := copy_body hg hr hs hd (by (clear * - hsN ht; omega) ) (by (clear * - hdN ht; omega) ) hword
    have hr' : RB r' N := ⟨hr.1,hr.2.1,hr.2.2.1,hr.2.2.2.1,hr.2.2.2.2.1,(by change r.src+1 ≤ N; omega),hr.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.1,((Nat.sub_le ..).trans hr.2.2.2.2.2.2.2.2.1),ha,(by change r.dst+1 ≤ N; omega),hr.2.2.2.2.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.2.2.2.2⟩
    have hrec := ih (r:=r') (m:=m') (good_upd hg ha) hr' (by dsimp [r',advanced];omega) (by dsimp [r',advanced];omega)
      (by dsimp [r',advanced];omega) (by dsimp [r',advanced];omega) (by dsimp [r',advanced];omega) (by dsimp [r',advanced];omega) htail
    have he : copied r' xs = copied r (a::xs) := by simp [copied,r',advanced,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
    rw [he] at hrec
    have full := sim_again (by decide : 10 ≤ 15) (m:=r.mem m) (by change r.todo ≠ 0; omega) (show r.todo ≤ N from hr.2.2.2.2.2.2.2.2.1)
       (show r'.mem m' 15 = 0 by rfl) hb hrec
    rw [show 7*(xs.length+1)+1=2+5+(7*xs.length+1) by omega]; exact full

def takeRow (rhs : Bool) : Cmd := Cmd.seq (.op (.add 7 (if rhs then 8 else 5) 15)) (Cmd.seq (.op (.add 10 (if rhs then 14 else 6) 15)) (copyLoop))

def readRow (r : R) (rhs : Bool) : R := {r with src := if rhs then r.ptrR else r.ptrL, todo := if rhs then r.widthR else r.widthL}

def away (p len q count : ℕ) : Prop := p+len ≤ q ∨ q+count ≤ p

private theorem away_mono {p l q c x y : ℕ} (h : away p l q c) (hl : x ≤ l) (hc : y ≤ c) : away p x q y :=
  h.elim (fun h => Or.inl ((Nat.add_le_add_left hl _).trans h)) (fun h => Or.inr ((Nat.add_le_add_left hc _).trans h))
private theorem away_tail {p l q c a b : ℕ} (h : away p (a+l) q (b+c)) : away (p+a) l (q+b) c := by
  rcases h with h|h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)
private theorem away_same_left {p l q c b : ℕ} (h : away p l q (b+c)) : away p l (q+b) c := by
  rcases h with h|h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)
private theorem away_tail_left {p l q c a : ℕ} (h : away p (a+l) q c) : away (p+a) l q c := by
  rcases h with h|h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

private theorem rb_read {r N} (hr : RB r N) (side : Bool) : RB (readRow r side) N := by
  cases side
  · exact ⟨hr.1,hr.2.1,hr.2.2.1,hr.2.2.2.1,hr.2.2.2.2.1,hr.2.2.2.1,hr.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.1,hr.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.2.2.2.2⟩
  · exact ⟨hr.1,hr.2.1,hr.2.2.1,hr.2.2.2.1,hr.2.2.2.2.1,hr.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem take_row {r : R} {m : Mem} {N : ℕ} {xs : Row} (side : Bool)
    (hg : Good m N) (hr : RB r N) (ri := readRow r side) (eri : ri = readRow r side := by rfl)
    (hs : 16 ≤ ri.src) (hd : 16 ≤ r.dst) (hsN : ri.src+xs.length ≤ N) (hdN : r.dst+xs.length ≤ N)
    (hne : away ri.src xs.length r.dst xs.length) (ht : ri.todo = xs.length) (hspan : Span m ri.src xs) :
    Sim (takeRow side) (r.mem m) ((copied ri xs).mem (writeWords m r.dst xs)) (3+7*xs.length) N := by
  subst ri
  have hr' : RB (readRow r side) N := rb_read hr side
  have last := copy_run hg hr' hs hd hsN hdN (Or.symm hne) ht hspan
  have hstep : Sim (takeRow side) (r.mem m) ((copied (readRow r side) xs).mem (writeWords m r.dst xs)) (1+(1+(7*xs.length+1))) N := by
    cases side
    · exact sim_seq (op_fromL hg hr) (sim_seq (op_widthL hg (r:={r with src:=r.ptrL}) (rb_write_src hr hr.2.2.2.1)) last)
    · exact sim_seq (op_fromR hg hr) (sim_seq (op_widthR hg (r:={r with src:=r.ptrR}) (rb_write_src hr hr.2.2.2.2.2.2.1)) last)
  rw [show 3+7*xs.length = 1+(1+(7*xs.length+1)) by omega]; exact hstep

private theorem copied_bound {r m xs N} (hr : RB r N) (hg : Good m N) (hs : Span m r.src xs)
    (hsN : r.src+xs.length ≤ N) (hdN : r.dst+xs.length ≤ N) : RB (copied r xs) N := by
  have h := fold_le (show r.word ≤ N from hr.2.2.2.2.2.2.2.2.2.1) (span_bound hg hs)
  exact ⟨hr.1,hr.2.1,hr.2.2.1,hr.2.2.2.1,hr.2.2.2.2.1,hsN,hr.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.1,(Nat.zero_le _),h,hdN,hr.2.2.2.2.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.2.2.2.2⟩


def pairBody : Cmd := Cmd.seq (takeRow false) (Cmd.seq (takeRow true) (Cmd.seq (.op (.add 8 8 14)) (.op (.sub 9 9 13))))
def innerLoop := Cmd.whileNZ 9 pairBody

def base (r : R) := (r.right,r.baseR,r.widthL,r.widthR)
def innerKeep (r : R) := (base r,r.ptrL,r.left)

private theorem pair_body {r : R} {m : Mem} {N : ℕ} {a b : Row}
    (hg : Good m N) (hr : RB r N) (hA : Span m r.ptrL a) (hB : Span m r.ptrR b)
    (hwa : r.widthL = a.length) (hwb : r.widthR = b.length)
    (hl : 16 ≤ r.ptrL) (hh : 16 ≤ r.ptrR) (hd : 16 ≤ r.dst)
    (hc1 : r.ptrL+a.length ≤ N) (hc2 : r.ptrR+b.length ≤ N) (hc3 : r.dst+(a++b).length ≤ N)
    (hne1 : away r.ptrL a.length r.dst (a++b).length) (hne2 : away r.ptrR b.length r.dst (a++b).length) :
    ∃ r' : R, RB r' N ∧ innerKeep r' = innerKeep r ∧ r'.ptrR = r.ptrR+b.length ∧ r'.dst = r.dst+(a++b).length ∧
      r'.inner = r.inner-1 ∧ Sim pairBody (r.mem m) (r'.mem (writeWords m r.dst (a++b))) (8+7*(a++b).length) N := by
  simp only [List.length_append] at *
  let r1 := copied (readRow r false) a
  let m1 := writeWords m r.dst a
  have h1 := @take_row r m N a false hg hr (readRow r false) rfl hl hd hc1
    (by change r.dst+a.length ≤ N; omega) (away_mono hne1 le_rfl (Nat.le_add_right ..)) hwa hA
  have hg1 : Good m1 N := writeWords_bound hg (span_bound hg hA)
  have hr1 : RB r1 N := copied_bound (rb_read hr false) hg (show Span m (readRow r false).src a from hA) hc1 (by change r.dst+a.length ≤ N; omega)
  have hB1 : Span m1 r.ptrR b := span_write_disjoint hB (away_mono hne2 le_rfl (Nat.le_add_right ..))
  let r2 := copied (readRow r1 true) b
  let m2 := writeWords m1 r1.dst b
  have hd1 : r1.dst = r.dst+a.length := rfl
  have hc3' : r1.dst+b.length ≤ N := by omega
  have h2 := @take_row r1 m1 N b true hg1 hr1 (readRow r1 true) rfl hh (by omega) hc2 hc3' (away_same_left hne2) hwb hB1
  have hg2 : Good m2 N := writeWords_bound hg1 (span_bound hg1 hB1)
  have hr2 : RB r2 N := copied_bound (rb_read hr1 true) hg1 (show Span m1 (readRow r1 true).src b from hB1) hc2 hc3'
  let r3 := {r2 with ptrR := r2.ptrR+r2.widthR}
  have hr3 : RB r3 N := rb_write_ptrR hr2 (hwb ▸ hc2)
  let r4 := {r3 with inner := r3.inner-1}
  have hr4 : RB r4 N := rb_write_inner hr3 ((Nat.sub_le ..).trans hr3.2.2.2.2.2.2.2.1)
  have both := sim_seq h1 (sim_seq h2 (sim_seq (op_nextR hg2 hr2) (op_decInner hg2 hr3)))
  have h1keep : innerKeep r1 = innerKeep r := rfl
  have h2keep : innerKeep r2 = innerKeep r1 := rfl
  have h4keep : innerKeep r4 = innerKeep r2 := rfl
  have hhkeep := h4keep.trans (h2keep.trans h1keep)
  have hInner : r2.inner = r1.inner := rfl
  have hInner1 : r1.inner = r.inner := rfl
  have hin : r4.inner = r.inner-1 := congrArg (· - 1) (hInner.trans hInner1)
  refine ⟨r4,hr4,hhkeep,?_,?_,hin,?_⟩
  · change r.ptrR+r.widthR = r.ptrR+b.length; rw [hwb]
  · change r.dst+a.length+b.length = r.dst+(a.length+b.length); omega
  · rw [writeWords_append]
    change Sim pairBody _ (r4.mem m2) _ _
    rw [show 8+7*(a.length+b.length) = (3+7*a.length)+((3+7*b.length)+(1+1)) by omega]
    exact both

def fixedLeft (a : Row) (B : Table) : List ℕ := (B.map (a ++ ·)).flatten
@[simp] theorem fixedLeft_cons (a b : Row) (bs : Table) : fixedLeft a (b::bs) = (a++b)++fixedLeft a bs := rfl

private theorem inner_run {r : R} {m : Mem} {N : ℕ} {a : Row} {B : Table}
    (hg : Good m N) (hr : RB r N) (hA : Span m r.ptrL a) (hB : Span m r.ptrR B.flatten)
    (hwa : r.widthL = a.length) (hwb : Uniform r.widthR B) (hc : r.inner = B.length)
    (hl : 16 ≤ r.ptrL) (hh : 16 ≤ r.ptrR) (hd : 16 ≤ r.dst)
    (hc1 : r.ptrL+a.length ≤ N) (hc2 : r.ptrR+B.flatten.length ≤ N) (hc3 : r.dst+(fixedLeft a B).length ≤ N)
    (hne1 : away r.ptrL a.length r.dst (fixedLeft a B).length) (hne2 : away r.ptrR B.flatten.length r.dst (fixedLeft a B).length) :
    ∃ r' : R, RB r' N ∧ innerKeep r' = innerKeep r ∧ r'.ptrR = r.ptrR+B.flatten.length ∧ r'.dst = r.dst+(fixedLeft a B).length ∧
      r'.inner = 0 ∧ Sim innerLoop (r.mem m) (r'.mem (writeWords m r.dst (fixedLeft a B))) (1+B.length*(10+7*(r.widthL+r.widthR))) N := by
  induction B generalizing r m with
  | nil =>
    refine ⟨r,hr,rfl,rfl,rfl,hc,?_⟩
    change Sim innerLoop _ (r.mem m) (1+0*_) N
    rw [Nat.zero_mul]; exact sim_done (by decide) hc
  | cons b bs ih =>
    have hbW := (hwb b List.mem_cons_self).symm
    have htW : Uniform r.widthR bs := fun x hx => hwb x (List.mem_cons_of_mem b hx)
    rcases (span_append m r.ptrR b bs.flatten).mp hB with ⟨hBh,hBt⟩
    simp only [List.flatten_cons, fixedLeft_cons, List.length_append, List.length_cons] at hc hc2 hc3 hne1 hne2 ⊢
    obtain ⟨r1,hr1,hk,hp,hs,hi,hbody⟩ := pair_body hg hr hA hBh hwa hbW hl hh hd hc1 (by (clear * - hc2; omega) )
      (by simp only [List.length_append];omega) (by rw [List.length_append]; exact away_mono hne1 le_rfl (Nat.le_add_right ..))
      (by rw [List.length_append]; exact away_mono hne2 (Nat.le_add_right ..) (Nat.le_add_right ..))
    simp only [List.length_append] at hs hbody
    have hkF := hk
    simp only [innerKeep,base,Prod.mk.injEq] at hkF
    obtain ⟨⟨_,_,hwL,hwR⟩,hpL,_⟩ := hkF
    let m1 := writeWords m r.dst (a++b)
    have hg1 : Good m1 N := writeWords_bound hg (fun x hx => (List.mem_append.mp hx).elim (span_bound hg hA x) (span_bound hg hBh x))
    have hA1 : Span m1 r1.ptrL a := by
      rw [hpL]; apply span_write_disjoint hA; rw [List.length_append]; exact away_mono hne1 le_rfl (Nat.le_add_right ..)
    have hB1 : Span m1 r1.ptrR bs.flatten := by
      rw [hp]; apply span_write_disjoint hBt; rw [List.length_append]; exact away_tail_left (away_mono hne2 le_rfl (Nat.le_add_right ..))
    obtain ⟨r2,hr2,hk',hp',hs',hi',hrec⟩ := ih (r:=r1) (m:=m1) hg1 hr1 hA1 hB1 (hwL.trans hwa)
      (hwR.symm ▸ htW) (by (clear * - hc hi; omega) ) (by (clear * - hl hpL; omega) ) (by (clear * - hh hbW hp hwR; omega) ) (by (clear * - hwa hd hbW hs hwL hwR; omega) ) (by (clear * - hwa hc1 hs hwL hpL; omega) ) (by (clear * - hc2 hp; omega) ) (by (clear * - hc3 hs; omega) )
      (by rw [hpL,hs]; exact away_same_left hne1) (by rw [hp,hs]; exact away_tail hne2)
    have htotal := sim_again (by decide : 9 ≤ 15) (m:=r.mem m) (by change r.inner ≠ 0;omega)
      (show r.inner ≤ N from hr.2.2.2.2.2.2.2.1) (show r1.mem m1 15 = 0 by rfl) hbody hrec
    refine ⟨r2,hr2,hk'.trans hk,by omega,by omega,hi',?_⟩
    rw [writeWords_append]; rw [show r.dst+(a++b).length=r1.dst by simp only [List.length_append];omega]
    change Sim innerLoop _ (r2.mem (writeWords m1 r1.dst (fixedLeft a bs))) _ _
    rw [hwL,hwR] at htotal
    rw [show 1+(bs.length+1)*(10+7*(r.widthL+r.widthR)) = 2+(8+7*(a.length+b.length))+(1+bs.length*(10+7*(r.widthL+r.widthR))) by rw [Nat.add_mul,hwa,hbW];ring]
    exact htotal

def emitBody : Cmd := Cmd.seq (.op (.add 8 4 15)) (Cmd.seq (.op (.add 9 3 15)) (Cmd.seq (innerLoop) (Cmd.seq (.op (.add 5 5 6)) (.op (.sub 2 2 13)))))
def emitter : Cmd := .whileNZ 2 emitBody

def payload (A B : Table) : List ℕ := (pairRows A B).flatten
@[simp] theorem payload_cons (a : Row) (as bs : Table) : payload (a::as) bs = fixedLeft a bs ++ payload as bs := by
  simp [payload,pairRows,fixedLeft]




theorem pair_rows_run {r : R} {m : Mem} {N : ℕ} {A B : Table}
    (hg : Good m N) (hr : RB r N) (hA : Span m r.ptrL A.flatten) (hB : Span m r.baseR B.flatten)
    (hwa : Uniform r.widthL A) (hwb : Uniform r.widthR B) (hc : r.left = A.length) (hcr : r.right = B.length)
    (hl : 16 ≤ r.ptrL) (hh : 16 ≤ r.baseR) (hd : 16 ≤ r.dst)
    (hc1 : r.ptrL+A.flatten.length ≤ N) (hc2 : r.baseR+B.flatten.length ≤ N) (hc3 : r.dst+(payload A B).length ≤ N)
    (hne1 : away r.ptrL A.flatten.length r.dst (payload A B).length) (hne2 : away r.baseR B.flatten.length r.dst (payload A B).length) :
    ∃ r' : R, RB r' N ∧ base r' = base r ∧ r'.ptrL = r.ptrL+A.flatten.length ∧ r'.dst = r.dst+(payload A B).length ∧
      r'.left = 0 ∧ Sim emitter (r.mem m) (r'.mem (writeWords m r.dst (payload A B)))
        (1+A.length*(7+B.length*(10+7*(r.widthL+r.widthR)))) N := by
  induction A generalizing r m with
  | nil =>
    refine ⟨r,hr,rfl,rfl,rfl,hc,?_⟩
    change Sim emitter _ (r.mem m) (1+0*_) N
    rw [Nat.zero_mul]; exact sim_done (by decide) hc
  | cons a as ih =>
    have haW := (hwa a List.mem_cons_self).symm
    have htW : Uniform r.widthL as := fun x hx => hwa x (List.mem_cons_of_mem _ hx)
    rcases (span_append m r.ptrL a as.flatten).mp hA with ⟨hAh,hAt⟩
    simp only [List.flatten_cons,payload_cons,List.length_append,List.length_cons] at hc hc1 hc3 hne1 hne2 ⊢
    let i1 := {r with ptrR := r.baseR}
    let i2 := {i1 with inner := r.right}
    have hi1 : RB i1 N := rb_write_ptrR hr hr.2.2.1
    have hi2 : RB i2 N := rb_write_inner hi1 hr.2.1
    obtain ⟨r1,hr1,hk,_,hs,_,hinner⟩ := inner_run (r:=i2) hg hi2 hAh hB haW hwb hcr hl hh hd (by change r.ptrL+a.length ≤ N;omega) hc2
      (by change r.dst+(fixedLeft a B).length ≤ N;omega) (away_mono hne1 (Nat.le_add_right ..) (Nat.le_add_right ..))
      (away_mono hne2 le_rfl (Nat.le_add_right ..))
    change r1.dst = r.dst+(fixedLeft a B).length at hs
    change innerKeep r1 = innerKeep r at hk
    have hkF := hk
    simp only [innerKeep,base,Prod.mk.injEq] at hkF
    obtain ⟨⟨hright,hbase,hwL,hwR⟩,hpL,hleft⟩ := hkF
    let m1 := writeWords m r.dst (fixedLeft a B)
    have hg1 : Good m1 N := by
      apply writeWords_bound hg
      intro x hx
      obtain ⟨w,hw,hx⟩ := List.mem_flatten.mp hx
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hw
      rcases List.mem_append.mp hx with hx | hx
      · exact span_bound hg hAh _ hx
      · exact span_bound hg hB _ (List.mem_flatten.mpr ⟨b,hb,hx⟩)
    let r2 := {r1 with ptrL := r1.ptrL+r1.widthL}
    let r3 := {r2 with left := r2.left-1}
    have hpN : r1.ptrL + r1.widthL ≤ N := by omega
    have hr2 : RB r2 N := rb_write_ptrL hr1 hpN
    have hr3 : RB r3 N := rb_write_left hr2 ((Nat.sub_le ..).trans hr2.1)
    have body := sim_seq (op_initR hg hr) (sim_seq (op_initI hg hi1) (sim_seq hinner (sim_seq (op_nextL hg1 hr1) (op_decLeft hg1 hr2))))
    have hp : r3.ptrL = r.ptrL+a.length := by change r1.ptrL+r1.widthL = _;omega
    have hs' : r3.dst = r.dst+(fixedLeft a B).length := hs
    have hA1 : Span m1 r3.ptrL as.flatten := by rw [hp]; apply span_write_disjoint hAt; exact away_tail_left (away_mono hne1 le_rfl (Nat.le_add_right ..))
    have hB1 : Span m1 r3.baseR B.flatten := by change Span m1 r1.baseR _; rw [hbase];apply span_write_disjoint hB; exact away_mono hne2 le_rfl (Nat.le_add_right ..)
    obtain ⟨r4,hr4,hk',hp',hs'',hz',hrec⟩ := ih (r:=r3) (m:=m1) hg1 hr3 hA1 hB1 (hwL.symm ▸ htW) (hwR.symm ▸ hwb)
      (by change r1.left-1 = as.length;omega) (hright.trans hcr) (by (clear * - hl haW hwL hpL hp; omega) ) (by change 16 ≤ r1.baseR;omega) (by (clear * - hd hs hs'; omega) )
      (by (clear * - haW hc1 hwL hpL hp; omega) ) (by change r1.baseR+_ ≤ N;omega) (by (clear * - hc3 hs hs'; omega) ) (by rw [hp,hs']; exact away_tail hne1)
      (by change away r1.baseR _ r3.dst _; rw [hbase,hs']; exact away_same_left hne2)
    have full := sim_again (by decide : 2 ≤ 15) (m:=r.mem m) (by change r.left ≠ 0;omega)
      (show r.left ≤ N from hr.1) (show r3.mem m1 15 = 0 by rfl) body hrec
    refine ⟨r4,hr4,hk'.trans (show base r3 = base r from congrArg Prod.fst hk),by omega,by omega,hz',?_⟩
    rw [writeWords_append, ← hs']
    change Sim emitter _ (r4.mem (writeWords m1 r3.dst (payload as B))) _ _
    have he : 1+(as.length+1)*(7+B.length*(10+7*(r.widthL+r.widthR))) =
        2+(1+(1+((1+B.length*(10+7*(i2.widthL+i2.widthR)))+(1+1))))+(1+as.length*(7+B.length*(10+7*(r3.widthL+r3.widthR)))) := by
      change _ = 2+(1+(1+((1+B.length*(10+7*(r.widthL+r.widthR)))+(1+1))))+(1+as.length*(7+B.length*(10+7*(r1.widthL+r1.widthR))))
      rw [hwL,hwR];ring
    rw [he];exact full

open FasterExactColoring.ThreeColor.Supplement

def joinLists {a b : ℕ} (P : TwoLists a × TwoLists b) : TwoLists (a+b) := fun (i,v) =>
  Fin.addCases (fun x => P.1 (x,v)) (fun x => P.2 (x,v)) i

private theorem finRange_split (a b : ℕ) : List.finRange (a+b) =
    ((List.finRange a).map (Fin.castAdd b)) ++ ((List.finRange b).map (Fin.natAdd a)) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    by_cases hh : i < a
    · rw [List.getElem_append_left (by simpa using hh)]
      apply Fin.ext; simp
    · rw [List.getElem_append_right (by simpa using (Nat.not_lt.mp hh))]
      apply Fin.ext; simp;omega

theorem join_code {a b : ℕ} (L : TwoLists a) (K : TwoLists b) :
    twoListsCode (joinLists (L,K)) = twoListsCode L ++ twoListsCode K := by
  simp [twoListsCode, finRange_split a b, joinLists, List.flatMap_append, List.flatMap_map,Function.comp_def]

end TriangleEmit
namespace TriangleEmit
open TriangleRAM MinrankTW


def Field.reg : Field → ℕ
  | .ptrL => 5 | .widthL => 6 | .left => 2 | .baseR => 4 | .widthR => 14 | .right => 3 | .dst => 12

def Field.set (f : Field) (r : R) (x : ℕ) : R := match f with
  | .ptrL => {r with ptrL:=x} | .widthL => {r with widthL:=x} | .left => {r with left:=x}
  | .baseR => {r with baseR:=x} | .widthR => {r with widthR:=x}
  | .right => {r with right:=x} | .dst => {r with dst:=x}

attribute [local irreducible] Sim

private theorem field_bound (f : Field) {r x N} (hr : RB r N) (hx : x ≤ N) : RB (f.set r x) N := by
  cases f with
  | ptrL => exact ⟨hr.1,hr.2.1,hr.2.2.1,hx,hr.2.2.2.2.1,hr.2.2.2.2.2.1,hr.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.2.2.2.2⟩
  | widthL => exact ⟨hr.1,hr.2.1,hr.2.2.1,hr.2.2.2.1,hx,hr.2.2.2.2.2.1,hr.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.2.2.2.2⟩
  | left => exact ⟨hx,hr.2.1,hr.2.2.1,hr.2.2.2.1,hr.2.2.2.2.1,hr.2.2.2.2.2.1,hr.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.2.2.2.2⟩
  | baseR => exact ⟨hr.1,hr.2.1,hx,hr.2.2.2.1,hr.2.2.2.2.1,hr.2.2.2.2.2.1,hr.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.2.2.2.2⟩
  | widthR => exact ⟨hr.1,hr.2.1,hr.2.2.1,hr.2.2.2.1,hr.2.2.2.2.1,hr.2.2.2.2.2.1,hr.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.2.2.1,hx,hr.2.2.2.2.2.2.2.2.2.2.2.2⟩
  | right => exact ⟨hr.1,hx,hr.2.2.1,hr.2.2.2.1,hr.2.2.2.2.1,hr.2.2.2.2.2.1,hr.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.2.2.2.2⟩
  | dst => exact ⟨hr.1,hr.2.1,hr.2.2.1,hr.2.2.2.1,hr.2.2.2.2.1,hr.2.2.2.2.2.1,hr.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.2.1,hx,hr.2.2.2.2.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem store_low (r : R) (m : Mem) (a x : ℕ) (ha : a ≤ 1) :
    Function.update (r.mem m) a x = r.mem (Function.update m a x) := by
  cases a with
  | zero => exact mem_ext16 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl)
  | succ a => have hz : a=0 := by omega
              subst a; exact mem_ext16 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl)

private theorem span_change_low {m : Mem} {p a x : ℕ} {xs : List ℕ} (hs : Span m p xs) (ha : a < p) : Span (Function.update m a x) p xs := by
  apply span_ext hs; intro i hi _; exact (Function.update_of_ne (by omega : i ≠ a) _ _).symm

private theorem span_sub {m : Mem} {p : ℕ} {x : ℕ} {xs : List ℕ} (hs : Span m p (x::xs)) : m p = x ∧ Span m (p+1) xs := hs

private theorem read_field {m : Mem} {r : R} {N p x : ℕ} (f : Field) (hr : RB r N) (hg : Good m N) (hp0 : m 0 = p)
    (hp : 16 ≤ p) (hpN : p < N) (hword : m p = x) :
    Sim (.seq (.op (.load f.reg 0)) (.op (.add 0 0 13))) (r.mem m) ((f.set r x).mem (Function.update m 0 (p+1))) 2 N := by
  have h1 := sim_op (.load f.reg 0) (by cases f <;> dsimp only [Field.reg,small] <;> decide) (good_regs hg hr)
  change Sim _ _ (Function.update (r.mem m) f.reg (r.mem m (m 0))) _ _ at h1
  rw [hp0,mem_data hp,hword] at h1
  have up : Function.update (r.mem m) f.reg x = (f.set r x).mem m := by
    cases f with
    | ptrL => exact set_ptrL r m x
    | widthL => exact set_widthL r m x
    | left => exact set_left r m x
    | baseR => exact set_baseR r m x
    | widthR => exact set_widthR r m x
    | right => exact set_right r m x
    | dst => exact set_dst r m x
  rw [up] at h1
  have hr1 := field_bound f hr (show x ≤ N from hword ▸ hg p)
  have h2 := sim_op (.add 0 0 13) (by dsimp only [small]; decide) (good_regs hg hr1)
  change Sim _ _ (Function.update ((f.set r x).mem m) 0 (m 0+1)) _ _ at h2
  rw [hp0,store_low _ _ _ _ (by decide : 0 ≤ 1)] at h2
  exact sim_seq h1 h2

def scan : List Field → Cmd
  | [] => .skip
  | f::fs => Cmd.seq (.seq (.op (.load f.reg 0)) (.op (.add 0 0 13))) (scan fs)

def parsed : List Field → List ℕ → R → R
  | f::fs,x::xs,r => parsed fs xs (f.set r x)
  | _,_,r => r

private theorem scan_run {m : Mem} {r : R} {N p : ℕ} {xs : List ℕ} {fs : List Field} (hr : RB r N) (hg : Good m N) (hp0 : m 0 = p)
    (hp : 16 ≤ p) (hpN : p+xs.length ≤ N) (hlen : fs.length = xs.length) (hs : Span m p xs) :
    RB (parsed fs xs r) N ∧ Sim (scan fs) (r.mem m) ((parsed fs xs r).mem (Function.update m 0 (p+xs.length))) (2*xs.length) N := by
  induction fs generalizing xs m r p with
  | nil =>
    have he : xs = [] := List.length_eq_zero_iff.mp (by simpa using hlen.symm)
    subst xs; simp only [parsed,List.length_nil,Nat.add_zero,Nat.mul_zero]
    rw [← hp0,Function.update_eq_self]; exact ⟨hr, by unfold Sim; intro pc; simpa only [scan,Nat.zero_mul] using skip_runs pc (r.mem m)⟩
  | cons f fs ih =>
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      obtain ⟨hword,htail⟩ := span_sub hs
      simp only [List.length_cons] at hpN hlen ⊢
      have h := read_field f hr hg hp0 hp (by (clear * - hpN hlen; omega) ) hword
      obtain ⟨hr',h'⟩ := ih (m:=Function.update m 0 (p+1)) (r:=f.set r x) (p:=p+1)
        (field_bound f hr (hword ▸ hg _)) (good_upd hg (by (clear * - hpN hlen; omega) )) (by simp) (by (clear * - hp; omega) ) (by (clear * - hpN hlen; omega) ) (by (clear * - hlen; omega) )
        (span_change_low htail (by (clear * - hp; omega) ))
      refine ⟨hr',?_⟩
      have run := sim_seq h h'
      simp only [Function.update_idem] at run
      change Sim _ _ ((parsed fs xs (f.set r x)).mem (Function.update m 0 _)) _ _
      simpa [scan, Nat.mul_add, Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using run



def result (rhs : Table) : List Layer → Table
  | [] => rhs
  | L::ls => result (pairRows L.table rhs) ls

def fields : List Field := [.ptrL,.widthL,.left,.baseR,.widthR,.right,.dst]

def descriptor (L : Layer) (addr width : ℕ) (rhs : Table) : List ℕ :=
  [L.atAddr, L.width, L.table.length, addr, width, rhs.length, L.dest]

def stream (addr width : ℕ) (rhs : Table) : List Layer → List ℕ
  | [] => [rhs.length,1+rhs.flatten.length]
  | L::ls => descriptor L addr width rhs ++ stream L.dest (L.width+width) (pairRows L.table rhs) ls

theorem stream_length (addr width : ℕ) (rhs : Table) (ls : List Layer) : (stream addr width rhs ls).length = 7*ls.length+2 := by
  induction ls generalizing addr width rhs with
  | nil => rfl
  | cons L ls ih =>
    rw [stream, List.length_append, ih]
    change 7+(7*ls.length+2)=7*(ls.length+1)+2; omega

def outerStage : Cmd := Cmd.seq (scan fields) (Cmd.seq (emitter) (.op (.sub 1 1 13)))
def drive : Cmd := .whileNZ 1 outerStage


def layout (N p addr width : ℕ) (rhs : Table) : List Layer → Prop
  | [] => addr = 17
  | L::ls =>
    17 ≤ L.atAddr ∧ 17 ≤ L.dest ∧ Uniform L.width L.table ∧
    L.atAddr+L.table.flatten.length ≤ N ∧ L.dest+(payload L.table rhs).length ≤ N ∧
    away L.atAddr L.table.flatten.length L.dest (payload L.table rhs).length ∧
    away addr rhs.flatten.length L.dest (payload L.table rhs).length ∧
    away (p+7) (7*ls.length+2) L.dest (payload L.table rhs).length ∧
    (∀ b ∈ ls, away b.atAddr b.table.flatten.length L.dest (payload L.table rhs).length) ∧
    layout N (p+7) L.dest (L.width+width) (pairRows L.table rhs) ls

def ticks (w : ℕ) (rhs : Table) : List Layer → ℕ
  | [] => 1
  | L::ls => 18 + L.table.length*(7+rhs.length*(10+7*(L.width+w))) +
    ticks (L.width+w) (pairRows L.table rhs) ls

private theorem payload_bound {A B : Table} {m : Mem} {pa pb N : ℕ} (hg : Good m N)
    (hA : Span m pa A.flatten) (hB : Span m pb B.flatten) : ∀ x ∈ payload A B, x ≤ N := by
  intro x hx
  obtain ⟨z,hz,hx⟩ := List.mem_flatten.mp hx
  obtain ⟨a,ha,b,hb,rfl⟩ := by simpa [pairRows] using hz
  rcases List.mem_append.mp hx with h|h
  · exact span_bound hg hA _ (List.mem_flatten.mpr ⟨a,ha,h⟩)
  · exact span_bound hg hB _ (List.mem_flatten.mpr ⟨b,hb,h⟩)





theorem drive_run {m : Mem} {r : R} {N p addr width : ℕ} {rhs : Table} {ls : List Layer}
    (hr : RB r N) (hg : Good m N) (hp0 : m 0 = p) (hc : m 1 = ls.length)
    (hp : 17 ≤ p) (hpN : p+(7*ls.length+2) ≤ N) (hs : Span m p (stream addr width rhs ls))
    (ha : 17 ≤ addr) (haN : addr+rhs.flatten.length ≤ N) (hspan : Span m addr rhs.flatten) (hwidth : Uniform width rhs)
    (hlocal : ∀ e ∈ ls, 17 ≤ e.atAddr ∧ Span m e.atAddr e.table.flatten) (hlay : layout N p addr width rhs ls) :
    ∃ (r' : R) (m' : Mem), RB r' N ∧ Good m' N ∧ m' 0 = p+7*ls.length ∧ m' 1 = 0 ∧
      Span m' 17 (result rhs ls).flatten ∧ Span m' (m' 0) [(result rhs ls).length,1+(result rhs ls).flatten.length] ∧
      Sim drive (r.mem m) (r'.mem m') (ticks width rhs ls) N := by
  induction ls generalizing m r p addr width rhs with
  | nil =>
    change addr = 17 at hlay; subst addr
    exact ⟨r,m,hr,hg,by simpa using hp0,hc,hspan,hp0 ▸ hs,sim_done (by decide) hc⟩
  | cons L ls ih =>
    obtain ⟨haddr,hdst,hu,hLbound,hDbound,hdL,hdB,hdS,hdT,htail⟩ := hlay
    let head := descriptor L addr width rhs
    have hlen : head.length = 7 := rfl
    let fs := stream L.dest (L.width+width) (pairRows L.table rhs) ls
    have hfs : fs.length = 7*ls.length+2 := stream_length _ _ _ _
    rcases (span_append m p head fs).mp hs with ⟨hhead,hsTail⟩
    have h1 : p+head.length ≤ N := by simp only [List.length_cons,Nat.mul_add,Nat.mul_one] at hpN;omega
    obtain ⟨hr1,hscan⟩ := scan_run (fs:=fields) hr hg hp0 (by (clear * - hp; omega) ) h1 (by rfl) hhead
    let r1 := parsed fields head r
    let m1 := Function.update m 0 (p+7)
    change Sim (scan fields) (r.mem m) (r1.mem m1) 14 N at hscan
    change RB r1 N at hr1
    have hg1 : Good m1 N := good_upd hg (by (clear * - hc hpN hlen h1; omega) )
    have hL := (hlocal L List.mem_cons_self).2
    have hL1 : Span m1 L.atAddr L.table.flatten := span_change_low hL (by (clear * - haddr; omega) )
    have hR1 : Span m1 addr rhs.flatten := span_change_low hspan (by (clear * - ha; omega) )
    obtain ⟨r2,hr2,_,_,_,_,hemit⟩ := pair_rows_run (r:=r1) hg1 hr1 hL1 hR1 hu hwidth rfl rfl (by exact Nat.le_trans (by decide) haddr)
      (Nat.le_trans (by decide) ha) (Nat.le_trans (by decide) hdst) hLbound haN hDbound hdL hdB
    let words := payload L.table rhs
    let m2 := writeWords m1 L.dest words
    change Sim emitter (r1.mem m1) (r2.mem m2) (1+L.table.length*(7+rhs.length*(10+7*(L.width+width)))) N at hemit
    have hg2 : Good m2 N := writeWords_bound hg1 (payload_bound hg1 hL1 hR1)
    have hp2 : m2 0 = p+7 := by dsimp [m2];rw [writeWords_frame (Or.inl (by (clear * - hdst; omega) ))];simp [m1]
    have hc2 : m2 1 = (L::ls).length := by dsimp [m2];rw [writeWords_frame (Or.inl (by (clear * - hdst; omega) ))]; simpa [m1] using hc
    let m3 := Function.update m2 1 ls.length
    have hg3 : Good m3 N := good_upd hg2 (by have := hg2 1; simp only [List.length_cons] at hc2; omega)
    have hdec := sim_op (.sub 1 1 13) (by dsimp only [small]; decide) (good_regs hg2 hr2)
    change Sim _ _ (Function.update (r2.mem m2) 1 (m2 1-1)) _ _ at hdec
    rw [hc2,show (L::ls).length-1=ls.length by simp,store_low _ _ _ _ (by decide : 1 ≤ 1)] at hdec
    have stage := sim_seq hscan (sim_seq hemit hdec)
    have hp3 : m3 0 = p+7 := by simpa [m3] using hp2
    have hc3 : m3 1 = ls.length := by simp [m3]
    have hthrough (q : ℕ) (ys : List ℕ) (hq : 17 ≤ q) (hsq : Span m q ys) (hdq : away q ys.length L.dest words.length) : Span m3 q ys := by
      exact span_change_low (span_write_disjoint (span_change_low hsq (by (clear * - hq; omega)  : 0 < q)) hdq) (by (clear * - hq; omega) )
    have hS' : Span m3 (p+7) fs := hthrough _ _ (by (clear * - hp hp2 hp3; omega) ) (by simpa [hlen] using hsTail) (hfs ▸ hdS)
    have hloc' (e) (he : e ∈ ls) : 17 ≤ e.atAddr ∧ Span m3 e.atAddr e.table.flatten := by
      have hloc := hlocal e (List.mem_cons_of_mem L he)
      exact ⟨hloc.1, hthrough _ _ hloc.1 hloc.2 (hdT _ he)⟩
    have hnext : Span m3 L.dest words := span_change_low (writeWords_span _ _ _) (by (clear * - hdst; omega) )
    obtain ⟨r4,m4,hr4,hg4,hp4,hc4,hs4,hf4,hrec⟩ := ih hr2 hg3 hp3 hc3 (by (clear * - hp hp2 hp3; omega) )
      (by simp only [List.length_cons,Nat.mul_add,Nat.mul_one] at hpN;omega) hS'
      hdst hDbound hnext (uniform_pair hu hwidth) hloc' htail
    refine ⟨r4,m4,hr4,hg4,by simp only [List.length_cons,Nat.mul_add,Nat.mul_one];omega,hc4,hs4,hf4,?_⟩
    have full := sim_again (by decide : 1 ≤ 15) (m:=r.mem m) (by change m 1 ≠ 0; simp [hc]) (hg 1)
      (show r2.mem m3 15 = 0 from rfl) stage hrec
    rw [ticks,show ∀ x y : ℕ, 18+x+y = 2+(14+((1+x)+1))+y by omega]
    exact full

def finish : Cmd := Cmd.seq (.op (.load 16 0)) (Cmd.seq (.op (.add 0 0 13)) (.op (.load 1 0)))
def productWriter : Cmd := Cmd.seq (drive) (finish)

private theorem span_get {m : Mem} {p : ℕ} {xs : List ℕ} (hs : Span m p xs) (i : ℕ) (hi : i < xs.length) : m (p+i) = xs[i] := by
  induction xs generalizing i p with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simpa using hs.1
    | succ i => simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ih hs.2 i (by simpa using hi)

private theorem span_output {c : Config} {xs : List ℕ} (h : Span c.mem 16 xs) (hlen : c.mem 1 = xs.length) :
    FasterExactColoring.ThreeColor.output c = xs := by
  apply List.ext_getElem
  · simp [FasterExactColoring.ThreeColor.output,hlen]
  · intro i _ hi; simpa [FasterExactColoring.ThreeColor.output] using span_get h i hi

private theorem finish_run {r : R} {m : Mem} {N : ℕ} {F : Table} (hr : RB r N) (hg : Good m N) (hc : 17 ≤ m 0) (hpN : m 0+2 ≤ N)
    (hD : Span m 17 F.flatten) (hT : Span m (m 0) [F.length,1+F.flatten.length]) :
    ∃ m', Sim finish (r.mem m) (r.mem m') 3 N ∧ ∀ pc, FasterExactColoring.ThreeColor.output ⟨pc,r.mem m'⟩ = F.length::F.flatten := by
  obtain ⟨hl,ht⟩ := span_sub hT
  have hlen := (span_sub ht).1
  let m1 := Function.update m 16 F.length
  have h1 := sim_op (.load 16 0) (by dsimp only [small]; decide) (good_regs hg hr)
  change Sim _ _ (Function.update (r.mem m) 16 (r.mem m (m 0))) _ _ at h1
  rw [mem_data (by omega : 16 ≤ m 0),hl,set_data _ _ _ _ (by decide : 16 ≤ 16)] at h1
  have hg1 : Good m1 N := good_upd hg (hl ▸ hg _)
  have hp : m1 0 = m 0 := by simp [m1]
  have h2 := sim_op (.add 0 0 13) (by dsimp only [small]; decide) (good_regs hg1 hr)
  change Sim _ _ (Function.update (r.mem m1) 0 (m1 0+1)) _ _ at h2
  rw [hp,store_low _ _ _ _ (by decide : 0 ≤ 1)] at h2
  let m2 := Function.update m1 0 (m 0+1)
  have hg2 : Good m2 N := good_upd hg1 (by (clear * - hpN hp; omega) )
  have hv : r.mem m2 (m2 0) = 1+F.flatten.length := by
    have h0 : m2 0 = m 0+1 := by simp [m2]
    rw [h0,mem_data (by (clear * - hc hp h0; omega)  : 16 ≤ m 0+1)]
    rw [show m2 (m 0+1) = m1 (m 0+1) from Function.update_of_ne (Nat.succ_ne_zero _) ..,
      show m1 (m 0+1) = m (m 0+1) from Function.update_of_ne (by omega : m 0+1 ≠ 16) ..]; exact hlen
  have h3 := sim_op (.load 1 0) (by dsimp only [small]; decide) (good_regs hg2 hr)
  change Sim _ _ (Function.update (r.mem m2) 1 (r.mem m2 (m2 0))) _ _ at h3
  rw [hv,store_low _ _ _ _ (by decide : 1 ≤ 1)] at h3
  let m3 := Function.update m2 1 (1+F.flatten.length)
  refine ⟨m3, sim_seq h1 (sim_seq h2 h3), ?_⟩
  intro pc
  apply span_output
  · apply span_ext (m:=m3)
    · refine ⟨?_,span_change_low (span_change_low (span_change_low hD (by decide : 16 < 17)) (by decide : 0 < 17)) (by decide : 1 < 17)⟩
      exact (Function.update_of_ne (by decide : 16 ≠ 1) ..).trans ((Function.update_of_ne (by decide : 16 ≠ 0) ..).trans (Function.update_self ..))
    · intro i hi _; exact (mem_data hi).symm
  · change m3 1 = (F.length :: F.flatten).length
    exact (Function.update_self ..).trans (Nat.add_comm ..)



theorem product_writer_run {m : Mem} {r : R} {N p : ℕ} {ls : List Layer}
    (hr : RB r N) (hg : Good m N) (hp0 : m 0 = p) (hc : m 1 = ls.length)
    (hp : 17 ≤ p) (hpN : p+(7*ls.length+2) ≤ N) (hs : Span m p (stream 17 0 [[]] ls))
    (hlocal : ∀ e ∈ ls, 17 ≤ e.atAddr ∧ Span m e.atAddr e.table.flatten) (hlay : layout N p 17 0 [[]] ls) :
    ∃ final : Mem, Sim productWriter (r.mem m) final (ticks 0 [[]] ls + 3) N ∧
      ∀ pc, FasterExactColoring.ThreeColor.output ⟨pc,final⟩ = (result [[]] ls).length :: (result [[]] ls).flatten := by
  obtain ⟨r',m',hr',hg',hp',_,hD,hT,hRun⟩ := drive_run hr hg hp0 hc hp hpN hs (by decide) (by change 17+0 ≤ N;omega)
    (by trivial) (by intro x hx;simpa using hx) hlocal hlay
  obtain ⟨f,hf,hy⟩ := finish_run hr' hg' (by (clear * - hc hp hp'; omega) ) (by (clear * - hpN hp'; omega) ) hD hT
  exact ⟨_,sim_seq hRun hf,hy⟩

private theorem count_mono {rhs : Table} {ls : List Layer} (h : ∀ L ∈ ls, 0 < L.table.length) : rhs.length ≤ (result rhs ls).length := by
  induction ls generalizing rhs with
  | nil => rfl
  | cons L ls ih =>
    have hc := h L List.mem_cons_self
    exact (show rhs.length ≤ (pairRows L.table rhs).length by rw [pairRows_count]; exact Nat.le_mul_of_pos_left _ hc).trans (ih (fun K hK => h K (List.mem_cons_of_mem _ hK)))



private theorem tick_succ {a b w v s f n prev : ℕ} (ha : a ≤ f)
    (hh : (10+7*(v+w))*(a*b) ≤ (10+7*(v+w+s))*f)
    (hi : prev+3 ≤ (n+1)*(40+7*(v+w+s))*(f+1)) :
    18+a*(7+b*(10+7*(v+w)))+prev+3 ≤ (n+1+1)*(40+7*(w+(v+s)))*(f+1) := by
  rw [show w+(v+s)=v+w+s by omega, Nat.add_mul (n+1), one_mul,Nat.add_mul _ _ (f+1)]
  rw [Nat.mul_add a,← Nat.mul_assoc a b,Nat.mul_comm (a*b),Nat.mul_comm a 7]
  have hsmall : 18+7*a+(10+7*(v+w))*(a*b) ≤ (40+7*(v+w+s))*(f+1) := by
    rw [Nat.mul_succ,show (40+7*(v+w+s))*f = 30*f+(10+7*(v+w+s))*f by rw [← Nat.add_mul, ← Nat.add_assoc]]
    omega
  omega

theorem ticks_bound (rhs : Table) (w : ℕ) (ls : List Layer) (hrhs : 0 < rhs.length) (h : ∀ L ∈ ls, 0 < L.table.length) :
    ticks w rhs ls + 3 ≤ (ls.length+1) * (40+7*(w+(ls.map Layer.width).sum)) * ((result rhs ls).length+1) := by
  induction ls generalizing rhs w with
  | nil => simp [ticks,result]; nlinarith only [Nat.zero_le w,Nat.zero_le rhs.length,Nat.zero_le (w*rhs.length)]
  | cons L ls ih =>
    have hL := h L List.mem_cons_self
    have ht : ∀ K ∈ ls, 0 < K.table.length := fun K hK => h K (List.mem_cons_of_mem _ hK)
    have pos : 0 < (pairRows L.table rhs).length := by rw [pairRows_count];positivity
    have hres := ih (pairRows L.table rhs) (L.width+w) pos ht
    have hcount := count_mono (rhs:=pairRows L.table rhs) ht
    rw [pairRows_count] at hcount
    let final := (result (pairRows L.table rhs) ls).length
    let s := (ls.map Layer.width).sum
    change L.table.length * rhs.length ≤ final at hcount
    have hLeft : L.table.length ≤ final := le_trans (by exact Nat.le_mul_of_pos_right _ hrhs) hcount
    
    have hs : (10+7*(L.width+w))* (L.table.length*rhs.length) ≤ (10+7*(L.width+w+s))*final := Nat.mul_le_mul (by omega) hcount
    change ticks (L.width+w) (pairRows L.table rhs) ls + 3 ≤ (ls.length+1)*(40+7*(L.width+w+s))*(final+1) at hres
    simp only [ticks,result,List.length_cons,List.map_cons,List.sum_cons]
    change 18+L.table.length*(7+rhs.length*(10+7*(L.width+w)))+ticks (L.width+w) (pairRows L.table rhs) ls+3 ≤
      (ls.length+1+1)*(40+7*(w+(L.width+s)))*(final+1)
    exact tick_succ hLeft hs hres

end TriangleEmit
namespace TriangleEmit
open TriangleRAM MinrankTW FasterExactColoring.ThreeColor.Supplement


def blobsWidth (bs : List Blob) := (bs.map Blob.width).sum
def cardinality (bs : List Blob) := (bs.map (fun b => b.rows.length)).prod

def stride (bs : List Blob) := 40+8*bs.length+(blobsWidth bs+1)*(cardinality bs+1)
def allocate (s i : ℕ) : List Blob → List Layer
  | [] => []
  | b::bs => ⟨b.rows,(2*i+2)*s,b.width,if bs.isEmpty then 17 else (2*i+3)*s⟩ :: allocate s (i+1) bs

@[simp] theorem allocate_count (s i : ℕ) (bs : List Blob) : (allocate s i bs).length = bs.length := by
  induction bs generalizing i <;> simp [allocate, *]
@[simp] theorem allocate_width (s i : ℕ) (bs : List Blob) : ((allocate s i bs).map Layer.width).sum = blobsWidth bs := by
  induction bs generalizing i <;> simp [allocate,blobsWidth, *] at *

theorem allocated_lower (s i : ℕ) (bs : List Blob) : ∀ L ∈ allocate s i bs, (2*i+2)*s ≤ L.atAddr := by
  induction bs generalizing i with
  | nil => simp [allocate]
  | cons b bs ih =>
    intro L h; rcases List.mem_cons.mp h with rfl|h
    · rfl
    · exact le_trans (Nat.mul_le_mul_right s (by omega : 2*i+2 ≤ 2*(i+1)+2)) (ih _ _ h)

private theorem card_positive {bs : List Blob} (h : ∀ b ∈ bs, 0 < b.rows.length) : 0 < cardinality bs := by
  induction bs with
  | nil => decide
  | cons b bs ih => exact Nat.mul_pos (h _ List.mem_cons_self) (ih (fun e he => h e (List.mem_cons_of_mem _ he)))

theorem allocated_rows (s i : ℕ) (bs : List Blob) (rhs : Table) : (result rhs (allocate s i bs)).length = rhs.length * cardinality bs := by
  induction bs generalizing i rhs with
  | nil => simp [allocate,result,cardinality]
  | cons b bs ih => change (result (pairRows b.rows rhs) _).length = _; rw [ih,pairRows_count]; simp [cardinality]; ring

private theorem cap_three {a b c d f s : ℕ} (ha : a ≤ c) (hb : b ≤ d) (hf : f = a*b) (hs : 17+c*d ≤ s) : 17+f ≤ s := hf ▸ (Nat.add_le_add_left (Nat.mul_le_mul ha hb) _).trans hs
private theorem gap_two {p len out qty dest cap : ℕ} (h : out = 17 ∨ out = dest)
    (small : 17+qty ≤ cap) (lo : cap ≤ p) (hi : p+len ≤ dest) : away p len out qty :=
  h.elim (fun he => by subst out; exact Or.inr (small.trans lo)) (fun he => by subst out; exact Or.inl hi)

private theorem layout_aux (bs : List Blob) (s bcount i w addr : ℕ) (rhs : Table)
    (he : i+bs.length = bcount) (ha : addr = if bs.isEmpty || i == 0 then 17 else (2*i+1)*s)
    (hinit : i = 0 → rhs.flatten = []) (hslots : 17+(w+blobsWidth bs)*(rhs.length*cardinality bs) ≤ s) (hS : 7*bcount+2 ≤ s)
    (hr : Uniform w rhs) (hrpos : 0 < rhs.length) (hb : ∀ b ∈ bs, Uniform b.width b.rows ∧ 0 < b.rows.length) :
    layout ((2*bcount+4)*s) (s+7*i) addr w rhs (allocate s i bs) := by
  induction bs generalizing i w addr rhs with
  | nil => simpa [layout,allocate] using ha
  | cons b bs ih =>
    have hinfo := hb b List.mem_cons_self
    have ht : ∀ e ∈ bs, Uniform e.width e.rows ∧ 0 < e.rows.length := fun e he => hb e (List.mem_cons_of_mem _ he)
    have htailpos := card_positive (fun e he => (ht e he).2)
    have hproto := table_words hr; have hlocal := table_words hinfo.1
    have hrows := table_words (uniform_pair hinfo.1 hr)
    change (payload b.rows rhs).length = _ at hrows
    rw [pairRows_count] at hrows
    change 17+(w+(b.width+blobsWidth bs))*(rhs.length*(b.rows.length*cardinality bs)) ≤ s at hslots
    let W := w+(b.width+blobsWidth bs)
    let F := rhs.length*(b.rows.length*cardinality bs)
    have hCa : b.rows.length ≤ F := (Nat.le_mul_of_pos_right _ htailpos).trans (Nat.le_mul_of_pos_left _ hrpos)
    have hCb : rhs.length ≤ F := Nat.le_mul_of_pos_right _ (Nat.mul_pos hinfo.2 htailpos)
    have hCc : b.rows.length*rhs.length ≤ F := by
      rw [Nat.mul_comm b.rows.length rhs.length]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ htailpos)
    have haSize : 17+b.rows.flatten.length ≤ s := cap_three (show b.width ≤ W by dsimp [W]; omega) hCa hlocal hslots
    have hbSize : 17+rhs.flatten.length ≤ s := cap_three (show w ≤ W by dsimp [W]; omega) hCb hproto hslots
    have hdSize : 17+(payload b.rows rhs).length ≤ s := cap_three (show b.width+w ≤ W by dsimp [W]; omega) hCc hrows hslots
    let out := if bs.isEmpty then 17 else (2*i+3)*s
    change layout _ _ _ _ _ (⟨b.rows,(2*i+2)*s,b.width,out⟩ :: allocate s (i+1) bs)
    have hDest : out = 17 ∨ out = (2*i+3)*s := by dsimp [out];split <;> simp
    have hterm : (2*i+3)*s+s ≤ (2*bcount+4)*s := by
      rw [←Nat.succ_mul]; apply Nat.mul_le_mul_right; simp only [List.length_cons] at he; (clear * - he; omega)
    have hX : (2*i+1)*s = 2*i*s+s := Nat.succ_mul _ _
    have hY : (2*i+2)*s = 2*i*s+2*s := Nat.add_mul _ _ _
    have hZ : (2*i+3)*s = 2*i*s+3*s := Nat.add_mul _ _ _
    have hEnd : s+7*i+7+(7*(allocate s (i+1) bs).length+2) ≤ 2*s := by simp only [allocate_count];simp only [List.length_cons] at he;(clear * - he hS; omega)
    have hdlo : 17 ≤ out := by (clear * - hZ hdSize hDest; omega)
    have hdhi : out ≤ (2*i+3)*s := by (clear * - hZ hdSize hDest; omega)
    have aBound : (2*i+2)*s+b.rows.flatten.length ≤ (2*i+3)*s := by (clear * - haSize hY hZ; omega)
    refine ⟨?_,hdlo,hinfo.1,?_,?_,?_,?_,?_,?_,?_⟩
    · change 17 ≤ (2*i+2)*s; (clear * - hY haSize; omega)
    · exact aBound.trans ((Nat.le_add_right ..).trans hterm)
    · exact (Nat.add_le_add hdhi (show (payload b.rows rhs).length ≤ s by (clear * - hdSize; omega))).trans hterm
    · exact gap_two hDest hdSize (show s ≤ (2*i+2)*s by (clear * - hY; omega)) aBound
    · change away addr rhs.flatten.length out (payload b.rows rhs).length
      by_cases hz : i=0
      · have hh := hinit hz; simp [hz] at ha; exact Or.inl (by rw [ha,hh]; exact hdlo)
      · have hright : addr = (2*i+1)*s := by simpa [hz] using ha
        exact gap_two hDest hdSize (by (clear * - hright hX; omega)) (by (clear * - hright hX hZ hbSize; omega))
    · exact gap_two hDest hdSize (by omega) (by (clear * - hEnd hZ; omega))
    · intro e he';have hLo := allocated_lower s (i+1) bs e he'
      have hF : (2*(i+1)+2)*s = 2*i*s+4*s := by rw [show 2*(i+1)+2=2*i+4 by omega,Nat.add_mul]
      change away e.atAddr e.table.flatten.length out (payload b.rows rhs).length
      exact Or.inr (by (clear * - hdSize hLo hF hZ hdhi; omega))
    · change layout _ (s+7*i+7) out (b.width+w) (pairRows b.rows rhs) (allocate s (i+1) bs)
      rw [show s+7*i+7=s+7*(i+1) by ring]
      apply ih (i:=i+1) (w:=b.width+w) (addr:=out) (rhs:=pairRows b.rows rhs)
      · simp only [List.length_cons] at he;omega
      · have eq : 2*(i+1)+1=2*i+3 := by omega
        cases bs <;> simp only [out,List.isEmpty_nil,List.isEmpty_cons,Bool.false_or,Bool.true_or,Nat.succ_ne_zero,beq_iff_eq,if_false,if_true,eq] <;> rfl
      · omega
      · rw [pairRows_count]; simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, Nat.mul_assoc,Nat.mul_left_comm, Nat.mul_comm] using hslots
      · exact uniform_pair hinfo.1 hr
      · rw [pairRows_count]; exact Nat.mul_pos hinfo.2 hrpos
      · exact ht

private theorem allocated_info (s i : ℕ) (bs : List Blob) (hb : ∀ b ∈ bs, 0 < b.rows.length) :
    ∀ L ∈ allocate s i bs, 0 < L.table.length := by
  induction bs generalizing i with
  | nil => simp [allocate]
  | cons b bs ih =>
    intro L h; rcases List.mem_cons.mp h with rfl|h
    · exact hb _ List.mem_cons_self
    · exact ih _ (fun e he => hb e (List.mem_cons_of_mem b he)) _ h

end TriangleEmit

namespace TriangleEmit
open TriangleRAM MinrankTW



def descriptorWords (s : ℕ) (i prev w c : ℕ) : List (ℕ × ℕ) → List ℕ
  | [] => [c,1+w*c]
  | (kw,kc)::tail =>
    let dest := if tail.isEmpty then 17 else (2*i+3)*s
    [(2*i+2)*s,kw,kc,prev,w,c,dest] ++ descriptorWords s (i+1) dest (kw+w) (kc*c) tail

def sizes (bs : List Blob) := bs.map fun b => (b.width,b.rows.length)

theorem stream_eq_metadata (s i prev w : ℕ) (rhs : Table) (bs : List Blob)
    (hw : Uniform w rhs) (hb : ∀ b ∈ bs, Uniform b.width b.rows) :
    stream prev w rhs (allocate s i bs) = descriptorWords s i prev w rhs.length (sizes bs) := by
  induction bs generalizing i prev w rhs with
  | nil => simp [stream,allocate,descriptorWords,sizes,table_words hw]
  | cons b bs ih =>
    have hhead := hb b List.mem_cons_self
    have htail : ∀ e ∈ bs, Uniform e.width e.rows := fun e he => hb e (List.mem_cons_of_mem _ he)
    have ht := ih (i+1) (if bs.isEmpty then 17 else (2*i+3)*s) (b.width+w) (pairRows b.rows rhs)
      (uniform_pair hhead hw) htail
    rw [pairRows_count] at ht
    have hEmpty : (sizes bs).isEmpty = bs.isEmpty := by cases bs <;> rfl
    simp only [allocate,stream,descriptor,sizes,List.map_cons,descriptorWords]
    change _ = [_,_,_,_,_,_,(if (sizes bs).isEmpty then 17 else (2*i+3)*s)] ++ descriptorWords s (i+1) (if (sizes bs).isEmpty then 17 else (2*i+3)*s) (b.width+w) (b.rows.length*rhs.length) (sizes bs)
    rw [hEmpty]
    exact congrArg (fun l => [(2*i+2)*s,b.width,b.rows.length,prev,w,rhs.length,if bs.isEmpty then 17 else (2*i+3)*s] ++ l) ht

theorem layout_mono {s t p a w : ℕ} {rhs : Table} {ls : List Layer} (hst : s ≤ t)
    (h : layout s p a w rhs ls) : layout t p a w rhs ls := by
  induction ls generalizing p a w rhs with
  | nil => exact h
  | cons L ls ih =>
    obtain ⟨ha,hd,hu,hl,hr,h1,h2,h3,h4,ht⟩ := h
    exact ⟨ha,hd,hu,hl.trans hst,hr.trans hst,h1,h2,h3,h4,ih ht⟩


def capture (m : Mem) : R := ⟨m 2,m 3,m 4,m 5,m 6,m 7,m 8,m 9,m 10,m 11,m 12,m 14⟩
private lemma capture_bound {m : Mem} {N : ℕ} (hg : Good m N) (h1 : 1 ≤ N) : RB (capture m) N :=
  ⟨hg _,hg _,hg _,hg _,hg _,hg _,hg _,hg _,hg _,hg _,hg _,hg _,h1⟩

def initRegs : Cmd := Cmd.seq (.op (.const 13 1)) (.op (.const 15 0))
def preparedWriter : Cmd := Cmd.seq (initRegs) (productWriter)

attribute [local irreducible] Sim

private lemma init_regs_run (m : Mem) {N : ℕ} (hg : Good m N) (h1 : 1 ≤ N) :
    Sim initRegs m ((capture m).mem m) 2 N := by
  have ha := sim_op (.const 13 1) (by dsimp only [small]; decide) hg
  have hb := sim_op (.const 15 0) (by dsimp only [small]; decide) (good_upd (a:=13) hg h1)
  have he : Function.update (Function.update m 13 1) 15 0 = (capture m).mem m := by
    exact mem_ext16 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl)
  exact he ▸ sim_seq ha hb




end TriangleEmit

namespace TriangleIntegration
open TriangleCover TriangleEmit FasterExactColoring.ThreeColor.Supplement


def emitSeed (k w : ℕ) := twoListsCode (assignment (Words.seed k w))
def localRows (k : ℕ) : Table := (Words.table k).map (emitSeed k)

theorem decode_table (k : ℕ) : localRows k = (blockFamily k).map twoListsCode := by
  rw [← Words.table_correct]; simp only [localRows, Function.comp_def, List.map_map, List.map_inj_left, emitSeed, implies_true]

private theorem pair_eq {j b : ℕ} (A : List (TwoLists j)) (B : List (TwoLists b)) :
    pairRows (A.map twoListsCode) (B.map twoListsCode) = (((A.product B).map joinPair).map twoListsCode) := by
  induction A with
  | nil => rfl
  | cons x xs ih =>
    have eq : (x::xs).product B = B.map (Prod.mk x) ++ xs.product B := by simp only [List.product, List.flatMap_cons]
    rw [eq]; simp only [pairRows, List.map_map, Function.comp_def, List.map_cons, List.flatMap_cons, List.map_append] at ih ⊢
    exact congrArg₂ List.append (List.map_congr_left fun K _ => (join_code x K).symm) ih

private theorem result_fold (ls : List Layer) (t : Table) : result t ls = (ls.map Layer.table).foldl (fun r a => pairRows a r) t := by
  induction ls generalizing t with | nil => rfl | cons x xs ih => exact ih _

private theorem assembly_fold (bs : List ℕ) :
    (bs.reverse.map localRows).foldl (fun r a => pairRows a r) ([[]] : Table) = (assembled bs).map twoListsCode := by
  induction bs with
  | nil => rfl
  | cons j bs ih =>
    simp only [List.reverse_cons,List.map_append,List.map_singleton,List.foldl_append,List.foldl_cons,List.foldl_nil,ih,decode_table]
    exact pair_eq _ _

def blobs (n : ℕ) : List Blob := (blocks n (n+2).size).reverse.map fun k => ⟨9*k, localRows k⟩

def layers (n : ℕ) := allocate (stride (blobs n)) 0 (blobs n)

private theorem allocate_tables (s i : ℕ) (bs : List Blob) : (allocate s i bs).map Layer.table = bs.map Blob.rows := by
  induction bs generalizing i with | nil => rfl | cons b bs ih => simp only [allocate, List.isEmpty_iff, List.map_cons, ih]

private theorem transport_codes {a b : ℕ} (h : a = b) (F : List (TwoLists a)) :
    ((h ▸ F : List (TwoLists b)).map twoListsCode) = F.map twoListsCode := by cases h; rfl

theorem decode_result (n : ℕ) : result [[]] (layers n) = (fixedWidthFamily n).map twoListsCode := by
  rw [result_fold,layers, allocate_tables]; simp only [blobs,List.map_map,Function.comp_def]
  rw [fixedWidthFamily, transport_codes]; exact assembly_fold _

theorem output_result (n : ℕ) : (result [[]] (layers n)).length :: (result [[]] (layers n)).flatten = triangleFamilyCode (fixedWidthFamily n) := by
  rw [decode_result]; simp only [List.length_map, triangleFamilyCode, List.flatMap_def]

private theorem positive_table (k : ℕ) : 0 < (localRows k).length := by
  let f : TriangleVertex k → Fin 4 := fun v => ⟨v.2.val+1,by have := v.2.isLt; omega⟩
  have hf : triangleColoring f := fun i => ⟨fun x y h => Fin.ext (by simpa [f] using congrArg Fin.val h), ⟨2,rfl⟩⟩
  obtain ⟨L,hL,_⟩ := (blockFamily_spec k).2.2.1 f hf
  rw [decode_table,List.length_map]; exact List.length_pos_of_mem hL

private theorem sum_widths (ks : List ℕ) : (ks.map (9*·)).sum = 9*ks.sum := by
  induction ks with | nil => simp only [List.map_nil, List.sum_nil, mul_zero] | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add, Nat.add_left_cancel_iff]

private theorem layer_sizes (s i : ℕ) (bs : List Blob) : (allocate s i bs).length = bs.length ∧
    (allocate s i bs).map Layer.width = bs.map Blob.width := by
  induction bs generalizing i with
  | nil => simp only [allocate, List.length_nil, List.map_nil, and_self]
  | cons b bs ih => obtain ⟨hl,hw⟩ := ih (i+1); simp only [allocate, List.isEmpty_iff, List.length_cons, hl, Nat.add_left_cancel_iff, List.map_cons, hw, and_self]

private theorem shape (n : ℕ) : (layers n).length ≤ n ∧ ((layers n).map Layer.width).sum = 9*n ∧
    ∀ L ∈ layers n, 0 < L.table.length := by
  obtain ⟨hl,hw⟩ := layer_sizes (stride (blobs n)) 0 (blobs n)
  refine ⟨?_,?_,?_⟩
  · rw [layers,hl]; simp only [blobs,List.length_map,List.length_reverse]; by_cases h : n=0
    · simp only [blocks, h, ↓reduceIte, List.length_nil, Std.le_refl]
    · simp only [blocks, h, ↓reduceIte, List.length_append, List.length_replicate, List.length_cons, List.length_nil, zero_add, Order.add_one_le_iff]; have hd := Nat.div_le_self (n-1) (n+2).size; omega
  · rw [layers,hw]; simp only [blobs,List.map_map,Function.comp_def]; rw [sum_widths,List.sum_reverse,TriangleCover.blocks_sum]
  · intro L hL; have hh := List.mem_map_of_mem (f:=Layer.table) hL
    rw [layers,allocate_tables] at hh
    simp only [blobs,List.map_map,Function.comp_def, List.mem_map,List.mem_reverse] at hh
    obtain ⟨k,_,hk⟩ := hh; rw [← hk]; exact positive_table k

private theorem card_bound (n : ℕ) : (fixedWidthFamily n).length ≤ 2^(12*n) := by
  refine (fixedWidthFamily_spec n).1.1.length_le_card.trans_eq ?_
  calc
    _ = 16^(n*3) := by simp only [TwoLists, TriangleVertex, Fintype.card_pi, Fintype.card_finset, Fintype.card_fin, Nat.reducePow, prod_const, card_univ, Fintype.card_prod]
    _ = (2^4)^(n*3) := rfl
    _ = _ := by rw [← pow_mul]; congr 1; ring




def digitCode (a : ℕ) : Row := (List.finRange 3).flatMap fun v =>
  let s := Words.seedAt a
  twoListsCode.vertexList (localChoice s.1 s.2 v)

def expandWord : ℕ → ℕ → Row
  | 0, _ => []
  | k+1, w => digitCode (w%16) ++ expandWord k (w/16)

theorem expand_decode (k w : ℕ) : expandWord k w = emitSeed k w := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    rw [expandWord,ih]; unfold emitSeed twoListsCode
    rw [List.finRange_succ (n:=k)]; simp only [List.flatMap_cons,List.flatMap_map,Function.comp_def,assignment,Words.seed,Words.unpack,Fin.cons_zero,Fin.cons_succ,digitCode]

theorem raw_table (k : ℕ) : (Words.table k).map (expandWord k) = localRows k := by simp only [localRows, List.map_inj_left, expand_decode, implies_true]

private theorem blob_uniform (b : Blob) {n : ℕ} (hb : b ∈ blobs n) : Uniform b.width b.rows ∧ 0 < b.rows.length := by
  simp only [blobs,List.mem_map,List.mem_reverse] at hb
  obtain ⟨k,_,rfl⟩ := hb
  refine ⟨?_,positive_table k⟩
  change Uniform (9*k) (localRows k)
  rw [decode_table]; rintro x hx; obtain ⟨L,hL,rfl⟩ := List.mem_map.mp hx
  exact TriangleCover.listCode_length ((blockFamily_spec k).2.1 L hL)


private theorem layout_mono {N N' : ℕ} (hn : N ≤ N') (ls : List Layer) (p a w : ℕ) (T : Table)
    (hl : layout N p a w T ls) : layout N' p a w T ls := by
  induction ls generalizing p a w T with
  | nil => exact hl
  | cons L ls ih =>
    rcases hl with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩
    exact ⟨h1,h2,h3,h4.trans hn,h5.trans hn,h6,h7,h8,h9, ih _ _ _ _ h10⟩




open TriangleRAM FasterExactColoring.ThreeColor




end TriangleIntegration

namespace TriangleDimensions
open TriangleRAM TriangleRAM.WordTest MinrankTW FasterExactColoring.ThreeColor

private def eval (ops : List Op) (m : Mem) := ops.foldl (fun s o => o.exec s) m
private def jump (r pc h : ℕ) := 4 + r + pc + h
private lemma jump_le (r pc : ℕ) {h : ℕ} {m : Mem} (hb : Bounded h m) : jc r pc m ≤ jump r pc h := by
  have h1 := logLen_num r; have h2 := logLen_num pc; have h3 := logLen_num (m r); have h4 := hb r
  dsimp [jc,jump]; omega
private def small (h : ℕ) := 13*(h+1)*3^8
private theorem smallCost (ops : List Op) (hs : ops.length ≤ 8)
    (hh : ∀ op ∈ ops, ∀ i ∈ literals op, i ≤ 4096) {h : ℕ} (H : 4096 ≤ h) {m : Mem} (hb : Bounded h m) :
    linearCost ops m ≤ small h := by
  refine (linear_pre_bound ops hb (fun op hx i hy => (hh op hx i hy).trans H)).trans ?_
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hs)


def bitsBody : List Op := [.half 210 210,.add 211 211 212]
def bits := Cmd.whileNZ 210 (linear bitsBody)
private def tick (pc h : ℕ) := jump 217 (pc+20) h + small h + jump 15 pc h
private def loopC (k pc h : ℕ) := k*tick pc h + jump 217 (pc+20) h
private theorem size_half {x : ℕ} (hx : x ≠ 0) : x.size = (x/2).size+1 := by
  have h := Nat.size_bit (b:=Nat.bodd x) (n:=Nat.div2 x) (by rwa [Nat.bit_bodd_div2])
  rw [Nat.bit_bodd_div2] at h; exact h

theorem bits_runs (k a x pc h : ℕ) (m : Mem) (hk : x.size=k) (hw : m 210=x) (ha : m 211=a)
    (one : m 212=1) (z : m 15=0) (H : 4096 ≤ h) (hb : Bounded h m) (Hax : a+k≤h) :
    ∃ w, Bounded h w ∧ w 210=0 ∧ w 211=a+k ∧ (∀ i, i≠210 → i≠211 → w i=m i) ∧
      Runs bits pc m w (loopC k pc h) := by
  have exit : jc 210 (pc+bits.size) m ≤ jump 217 (pc+20) h := by
    apply (jump_le 210 _ hb).trans; have : bits.size = 4 := rfl; unfold jump; (clear * - this; omega)
  induction k generalizing a x m with
  | zero =>
    have : x=0 := Nat.size_eq_zero.mp hk
    refine ⟨m,hb,by (clear * - hw this; omega),by (clear * - ha; omega),fun _ _ _=>rfl,?_⟩
    simpa [bits,loopC] using (while_zero (b:=linear bitsBody) (pc:=pc) (show m 210=0 by (clear * - hw this; omega))).weaken exit
  | succ k ih =>
    have hx : x ≠ 0 := by rintro rfl; simp only [Nat.size_zero, Nat.right_eq_add, Nat.add_eq_zero_iff, one_ne_zero, and_false] at hk
    have hhalf := size_half hx
    let v := eval bitsBody m
    have st : v 210=x/2 ∧ v 211=a+1 ∧ ∀ i, i≠210 → i≠211 → v i=m i := by
      simp only [eval, bitsBody, List.foldl_cons, exec_half, hw, exec_add, ne_eq, Nat.succ_ne_self, not_false_eq_true, Function.update_of_ne, ha, Nat.reduceEqDiff, one, List.foldl_nil, Function.update_self, Nat.add_left_cancel_iff, Function.update_apply, true_and, v]; intro i h1 h2; simp only [h2, ↓reduceIte, h1]
    obtain ⟨vs,va,vf⟩ := st
    have bv : Bounded h v := by
      intro i; by_cases h1 : i=210
      · subst i; have := hb 210; (clear * - H hw vs this; omega)
      by_cases h2 : i=211
      · subst i; (clear * - hk Hax hhalf va; omega)
      rw [vf i h1 h2]; exact hb _
    have vz := (vf 15 (by decide) (by decide)).trans z
    obtain ⟨w,bw,wz,wa,wf,run⟩ := ih (a+1) (x/2) v (by (clear * - hk hhalf; omega) ) vs va
      ((vf 212 (by decide) (by decide)).trans one) vz bv (by (clear * - hk Hax hhalf va; omega) ) (by
        apply (jump_le 210 _ bv).trans; have : bits.size=4 := rfl; unfold jump; (clear * - this; omega))
    refine ⟨w,bw,wz,by (clear * - hk hhalf va wa; omega),fun i A B=>(wf i A B).trans (vf i A B),?_⟩
    apply (while_step (pc:=pc) (b:=linear bitsBody) (show m 210≠0 by (clear * - hw hx; omega)) vz (linear_runs bitsBody (pc+1) m) run).weaken
    have mid := smallCost bitsBody (by decide) (by decide) H hb
    have back := jump_le 15 pc bv
    change jc 210 (pc+bits.size) m + linearCost bitsBody m + jc 15 pc v + loopC k pc h ≤ _
    simp only [loopC,Nat.succ_mul,tick]; (clear * - exit mid back; omega)


def divBody : List Op := [.sub 214 214 211,.add 213 213 212,.sub 217 214 216]
def divide := Cmd.whileNZ 217 (linear divBody)

theorem divide_runs (q r a d pc h : ℕ) (m : Mem) (hd : 0<d) (hr : r<d) (hw : m 211=d)
    (one : m 212=1) (hprefix : m 213=a) (rem : m 214=q*d+r) (dm : m 216=d-1)
    (guard : m 217=m 214-(d-1)) (z : m 15=0) (H : 4096≤h) (hb : Bounded h m) (cap : a+q≤h) :
    ∃ w, Bounded h w ∧ w 213=a+q ∧ w 214=r ∧
      (∀ i, i≠213 → i≠214 → i≠217 → w i=m i) ∧ Runs divide pc m w (loopC q pc h) := by
  have exit : jc 217 (pc+divide.size) m ≤ jump 217 (pc+20) h := by
    apply (jump_le 217 _ hb).trans; have : divide.size = 5 := rfl; unfold jump; (clear * - this; omega)
  induction q generalizing a m with
  | zero =>
    simp only [Nat.zero_mul,Nat.zero_add] at rem
    refine ⟨m,hb,by (clear * - hprefix; omega),rem,fun _ _ _ _=>rfl,?_⟩
    simpa [divide,loopC] using (while_zero (b:=linear divBody) (pc:=pc) (show m 217=0 by (clear * - hd hr hw guard rem; omega))).weaken exit
  | succ q ih =>
    rw [Nat.succ_mul] at rem
    let v := eval divBody m
    have st : v 213=a+1 ∧ v 214=q*d+r ∧ v 217=v 214-(d-1) ∧ ∀ i, i≠213 → i≠214 → i≠217 → v i=m i := by
      simp only [v,eval,divBody,List.foldl_cons,List.foldl_nil,exec_sub,exec_add,Function.update_apply]; simp only [Nat.reduceEqDiff, ↓reduceIte, hprefix, one, Nat.add_left_cancel_iff, Nat.succ_ne_self, rem, hw, dm, ne_eq, true_and]
      constructor
      · (clear * - hw rem; omega)
      · intro i h1 h2 h3; simp only [h3, ↓reduceIte, h1, h2]
    obtain ⟨va,vr,vg,vf⟩ := st
    have bv : Bounded h v := by
      intro i; by_cases h1 : i=213
      · subst i; (clear * - cap va; omega)
      by_cases h2 : i=214
      · subst i; have := hb 214; (clear * - hd hw rem vr this; omega)
      by_cases h3 : i=217
      · subst i; have := hb 214; omega
      rw [vf i h1 h2 h3]; exact hb _
    have vz := (vf 15 (by decide) (by decide) (by decide)).trans z
    obtain ⟨w,bw,wa,wr,wf,run⟩ := ih (a+1) v ((vf 211 (by decide) (by decide) (by decide)).trans hw)
      ((vf 212 (by decide) (by decide) (by decide)).trans one) va vr
      ((vf 216 (by decide) (by decide) (by decide)).trans dm) vg vz bv (by (clear * - cap va; omega) ) (by
        apply (jump_le 217 _ bv).trans; have : divide.size=5 := rfl; unfold jump; (clear * - this; omega))
    refine ⟨w,bw,by (clear * - va wa; omega),wr,fun i A B C=>(wf i A B C).trans (vf i A B C),?_⟩
    apply (while_step (pc:=pc) (b:=linear divBody) (show m 217≠0 by (clear * - hd hr hw rem guard vr wr; omega)) vz (linear_runs divBody (pc+1) m) run).weaken
    have mid := smallCost divBody (by decide) (by decide) H hb
    have back := jump_le 15 pc bv
    change jc 217 (pc+divide.size) m + linearCost divBody m + jc 15 pc v + loopC q pc h ≤ _
    simp only [loopC,Nat.succ_mul,tick]; (clear * - exit mid back; omega)

end TriangleDimensions

namespace TriangleDimensions
open TriangleRAM TriangleRAM.WordTest MinrankTW FasterExactColoring.ThreeColor

def startOps : List Op := [.const 212 1,.const 211 0,.add 218 16 15,.add 210 218 212,.add 210 210 212]
def divOps : List Op := [.add 214 218 15,.const 213 0,.sub 216 211 212,.sub 217 214 216]
def handOps : List Op := [.add 140 211 15,.const 141 4096]
def prologue := Cmd.seq (linear startOps) (.seq bits (.seq (linear divOps) (.seq divide (linear handOps))))



def budget (pc n h : ℕ) := small h + (loopC (n+2).size (pc+5) h + (small h +
  (loopC (n/(n+2).size) (pc+13) h + small h)))

private theorem start_view (m : Mem) (n : ℕ) (hx : m 16=n) (hz : m 15=0) :
    let v:=eval startOps m; v 210=n+2 ∧ v 211=0 ∧ v 212=1 ∧ v 218=n ∧
      (∀ i, (i < 210 ∨ 218 < i) → v i=m i) ∧ (∀ i, i≠210 → i≠211 → i≠212 → i≠218 → v i=m i) := by
  simp only [eval, startOps, List.foldl_cons, exec_const, exec_add, ne_eq, Nat.reduceEqDiff, not_false_eq_true, Function.update_of_ne, hx, hz, add_zero, Function.update_self, Nat.succ_ne_self, Function.update_idem, List.foldl_nil, Nat.add_right_cancel_iff, Nat.add_left_cancel_iff, Function.update_apply, true_and]
  constructor
  · intro i hi
    have A : i≠210 := by omega
    have B : i≠211 := by omega
    have C : i≠212 := by omega
    have D : i≠218 := by omega
    simp only [A, ↓reduceIte, D, B, C]
  · intro i A B C D; simp only [A, ↓reduceIte, D, B, C]

private theorem div_view (m : Mem) (n d : ℕ) (hn : m 218=n) (hd : m 211=d) (ho : m 212=1) (hz : m 15=0) :
    let v:=eval divOps m; v 214=n ∧ v 213=0 ∧ v 216=d-1 ∧ v 217=n-(d-1) ∧
    ∀ i, i≠213 → i≠214 → i≠216 → i≠217 → v i=m i := by
  simp only [eval, divOps, List.foldl_cons, exec_add, hn, hz, add_zero, exec_const, exec_sub, ne_eq, Nat.reduceEqDiff, not_false_eq_true, Function.update_of_ne, hd, ho, Nat.succ_ne_self, Function.update_self, List.foldl_nil, Function.update_apply, true_and]; intro i A B C D; simp only [D, ↓reduceIte, C, A, B]



theorem run (pc n h : ℕ) (m : Mem) (hn : m 16=n) (z : m 15=0) (H : 4096≤h)
    (cap : n+2≤h) (bm : Bounded h m) :
    ∃ w, Bounded h w ∧ w 211=(n+2).size ∧ w 213=n/(n+2).size ∧ w 214=n%(n+2).size ∧
      w 218=n ∧ w 140=(n+2).size ∧ w 141=4096 ∧
      (∀ i, (i < 210 ∨ 218 < i) → i≠140 → i≠141 → w i=m i) ∧ Runs prologue pc m w (budget pc n h) := by
  let d := (n+2).size
  have dH : d≤n+2 := Nat.size_le.mpr Nat.lt_two_pow_self
  have dpos : 0<d := Nat.size_pos.mpr (by (clear * - hn; omega))
  let v := eval startOps m
  obtain ⟨vx,v0,v1,vn,vf,vfg⟩ := start_view m n hn z
  change v 210 = _ at vx; change v 211 = _ at v0;change v 212 = _ at v1;change v 218 = _ at vn
  have bv : Bounded h v := by
    intro i; by_cases A : i=210; · subst i; (clear * - cap vx vn; omega)
    by_cases B : i=211; · subst i; (clear * - hn cap vx v0 vn; omega)
    by_cases C : i=212; · subst i; (clear * - hn cap vx v1 vn; omega)
    by_cases D : i=218; · subst i; (clear * - cap vx vn; omega)
    exact (vfg i A B C D).le.trans (bm i)
  obtain ⟨b,bb,bz,bd,bf,rb⟩ := bits_runs d 0 (n+2) (pc+5) h v rfl vx v0 v1
    ((vf 15 (Or.inl (by decide))).trans z) H bv (by (clear * - cap dH vx vn; omega) )
  rw [Nat.zero_add] at bd
  let u := eval divOps b
  obtain ⟨un,uq,ud,ug,uf⟩ := div_view b n d ((bf 218 (by decide) (by decide)).trans vn) bd
    ((bf 212 (by decide) (by decide)).trans v1)
    ((bf 15 (by decide) (by decide)).trans ((vf 15 (Or.inl (by decide))).trans z))
  change u 214=_ at un; change u 213=_ at uq; change u 216=_ at ud; change u 217=_ at ug
  have bu : Bounded h u := by
    intro i; by_cases A : i=213; · subst i; (clear * - hn cap vx vn un uq; omega)
    by_cases B : i=214; · subst i; (clear * - cap vx vn un; omega)
    by_cases C : i=216; · subst i; (clear * - cap dH dpos vx vn bd un ud A B; omega)
    by_cases D : i=217; · subst i; (clear * - hn cap vx vn un ud ug A B C; omega)
    exact (uf i A B C D).le.trans (bb i)
  have u15 : u 15 = 0 := (uf 15 (by decide) (by decide) (by decide) (by decide)).trans
    ((bf 15 (by decide) (by decide)).trans ((vf 15 (Or.inl (by decide))).trans z))
  obtain ⟨a,ba,aq,ar,af,ra⟩ := divide_runs (n/d) (n%d) 0 d (pc+13) h u dpos (Nat.mod_lt _ dpos)
    ((uf 211 (by decide) (by decide) (by decide) (by decide)).trans bd)
    ((uf 212 (by decide) (by decide) (by decide) (by decide)).trans ((bf 212 (by decide) (by decide)).trans v1)) uq
    (un.trans (Nat.div_add_mod' n d).symm) ud (by rw [un];exact ug) u15 H bu (by have := Nat.div_le_self n d; (clear * - cap vx vn un this; omega))
  rw [Nat.zero_add] at aq
  have a15 := (af 15 (by decide) (by decide) (by decide)).trans u15
  have ad := (af 211 (by decide) (by decide) (by decide)).trans ((uf 211 (by decide) (by decide) (by decide) (by decide)).trans bd)
  let f:=eval handOps a
  have ff : f 140=d ∧ f 141=4096 ∧ ∀ i, i≠140 → i≠141 → f i=a i := by
    simp only [eval, handOps, List.foldl_cons, exec_add, ad, a15, add_zero, exec_const, List.foldl_nil, ne_eq, Nat.reduceEqDiff, not_false_eq_true, Function.update_of_ne, Function.update_self, Function.update_apply, true_and, f]; intro i A B; simp only [B, ↓reduceIte, A]
  obtain ⟨f140,f141,fr⟩ := ff
  refine ⟨f,?_,(fr _ (by decide) (by decide)).trans ad,(fr _ (by decide) (by decide)).trans aq,
    (fr _ (by decide) (by decide)).trans ar,?_,f140,f141,?_,?_⟩
  · intro i; by_cases A : i=140; · subst i; (clear * - cap dH vx vn bd un ad f140; omega)
    by_cases B : i=141; · subst i; (clear * - H f141; omega)
    exact (fr i A B).le.trans (ba i)
  · exact (fr _ (by decide) (by decide)).trans ((af 218 (by decide) (by decide) (by decide)).trans
      ((uf 218 (by decide) (by decide) (by decide) (by decide)).trans ((bf 218 (by decide) (by decide)).trans vn)))
  · intro i hi A B; exact (fr _ A B).trans ((af i (by (clear * - hi A B; omega) ) (by (clear * - hi A B; omega) ) (by (clear * - hi A B; omega) )).trans
      ((uf i (by (clear * - hi A B; omega) ) (by (clear * - hi A B; omega) ) (by (clear * - hi A B; omega) ) (by (clear * - hi A B; omega) )).trans ((bf i (by (clear * - hi A B; omega) ) (by (clear * - hi A B; omega) )).trans (vf i hi))))
  · have rs := (linear_runs startOps pc m).weaken (smallCost startOps (by decide) (by decide) H bm)
    have ru := (linear_runs divOps (pc+5+bits.size) b).weaken (smallCost divOps (by decide) (by decide) H bb)
    have rf := (linear_runs handOps (pc+13+divide.size) a).weaken (smallCost handOps (by decide) (by decide) H ba)
    have e1 : (linear startOps).size=5 := rfl
    have e2 : pc+5+bits.size+(linear divOps).size=pc+13 := by rfl
    have expr := seq_runs ra rf
    rw [← e2] at expr
    have expr' := seq_runs ru expr
    rw [← e1] at rb expr'
    exact seq_runs rs (seq_runs rb expr')



theorem start (n pc : ℕ) : ∃ w, Bounded (n+4096) w ∧ w 211=(n+2).size ∧
    w 213=n/(n+2).size ∧ w 214=n%(n+2).size ∧ w 218=n ∧ w 140=(n+2).size ∧ w 141=4096 ∧
    (∀ i, (i < 210 ∨ 218 < i) → i≠140 → i≠141 → w i=initialMemory [n] i) ∧
    Runs prologue pc (initialMemory [n]) w (budget pc n (n+4096)) := by
  apply run; · rfl
  · rfl
  · omega
  · omega
  intro i
  simp only [initialMemory,List.length_singleton]; split
  · omega
  split
  · cases hi : i-16 <;> simp [List.getD]
  · omega

theorem budget_poly (pc n : ℕ) : budget pc n (n+4096) ≤ (20*pc+6000000000)*(n+1)^2 := by
  let d:=(n+2).size
  have dL : d≤n+2 := Nat.size_le.mpr Nat.lt_two_pow_self
  have qL := Nat.div_le_self n d
  change small _ + (loopC d _ _ + (small _ + (loopC (n/d) _ _ + small _))) ≤ _
  calc
    _ ≤ small _ + (loopC (n+2) (pc+5) (n+4096) + (small _ + (loopC n (pc+13) (n+4096) + small _))) := by
      unfold loopC; gcongr
    _ ≤ _ := by simp only [loopC,small,tick,jump]; ring_nf; omega

end TriangleDimensions

namespace TriangleDimensions
open TriangleCover TriangleIntegration TriangleEmit



def reversedWidths (d q r : ℕ) : List ℕ :=
  if r=0 then List.replicate q d else r :: List.replicate q d

theorem blocks_reverse (n d : ℕ) (hd : 0<d) :
    (blocks n d).reverse = reversedWidths d (n/d) (n%d) := by
  by_cases hn : n=0
  · subst n; simp only [blocks, ↓reduceIte, List.reverse_nil, reversedWidths, Nat.zero_mod, Nat.zero_div, List.replicate_zero]
  rw [blocks,if_neg hn,List.reverse_append,List.reverse_replicate,List.reverse_singleton,List.singleton_append]
  have decomp := Nat.div_add_mod' n d
  have hlt := Nat.mod_lt n hd
  by_cases hr : n%d = 0
  · simp only [hr,Nat.add_zero] at decomp
    have qpos : 0<n/d := by by_contra! h; rw [Nat.eq_zero_of_le_zero h] at decomp; simp_all
    have qsucc : n/d = (n/d-1)+1 := by omega
    have hcopy := congrArg (·*d) qsucc
    rw [Nat.succ_mul] at hcopy
    have split : n-1 = (d-1)+(n/d-1)*d := by omega
    have hd' : d-1<d := by (clear * - hd decomp hcopy split; omega)
    rw [split,Nat.add_mul_div_right _ _ hd,Nat.div_eq_of_lt hd', Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hd']
    simp only [reversedWidths,hr,if_true,Nat.zero_add]; conv_rhs => rw [qsucc,List.replicate_succ]
    rw [Nat.sub_add_cancel hd]
  · have split : n-1 = (n%d-1)+(n/d)*d := by omega
    have hr' : n%d-1<d := by omega
    rw [split,Nat.add_mul_div_right _ _ hd,Nat.div_eq_of_lt hr',Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hr']
    simp only [reversedWidths,if_neg hr,Nat.zero_add,Nat.sub_add_cancel (show 1≤n%d by omega)]



theorem blob_shape (n : ℕ) :
    let d := (n+2).size
    let full : Blob := ⟨9*d, localRows d⟩
    let tail : Blob := ⟨9*(n%d), localRows (n%d)⟩
    blobs n = if n%d=0 then List.replicate (n/d) full else tail :: List.replicate (n/d) full := by
  dsimp only
  rw [blobs,blocks_reverse n _ (Nat.size_pos.mpr (by omega))]
  by_cases hr : n%(n+2).size=0 <;> simp [reversedWidths,hr]


theorem blobs_of_regs (n : ℕ) (w : TriangleRAM.Mem) (hw : w 211=(n+2).size)
    (hq : w 213=n/(n+2).size) (hr : w 214=n%(n+2).size) :
    blobs n = if w 214=0 then List.replicate (w 213) (⟨9*w 211,localRows (w 211)⟩ : Blob)
      else ⟨9*w 214, localRows (w 214)⟩ :: List.replicate (w 213) ⟨9*w 211, localRows (w 211)⟩ := by
  rw [hw,hq,hr]; exact blob_shape n
end TriangleDimensions
namespace TriangleRelocate
open TriangleIntegration TriangleRAM TriangleEmit MinrankTW
abbrev M := TriangleRAM.Mem
def Good (h : ℕ) (m : M) := ∀ i, m i ≤ h
def L (h pc : ℕ) := 8*(logLen (2^40*h+4096+pc)+1)
private theorem ll {a b : ℕ} (h : a ≤ b) : logLen a ≤ logLen b := Nat.succ_le_succ (Nat.size_le_size h)
def literals : Op → List ℕ
  | .const i v => [i,v] | .add i j k | .sub i j k => [i,j,k]
  | .half i j | .load i j | .store i j => [i,j]
private theorem op_bounds (a : Op) {h : ℕ} {m : M} (hg : Good h m) (ha : ∀ v ∈ literals a, v ≤ h) :
    Good (2*h) (a.exec m) ∧ a.cost m ≤ 1+6*logLen (2*h) := by
  have hv : ∀ i, m i ≤ h := hg
  constructor
  · intro i;cases a <;> simp only [literals, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at ha <;> simp [Function.update_apply] <;> grind
  · apply Op.cost_le; intro x hx;apply ll;cases a <;> simp only [literals, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at ha <;> simp only [Op.words, List.mem_cons, List.not_mem_nil, or_false] at hx <;> grind
private theorem cost_aux (ops : List Op) {h : ℕ} {m : M} (hg : Good h m) (ha : ∀ p ∈ ops, ∀ v ∈ literals p,v ≤ h) :
    linearCost ops m ≤ ops.length*(1+6*logLen (2^ops.length*h)) := by
  induction ops generalizing h m with
  | nil => simp [linearCost]
  | cons p ps ih =>
    obtain ⟨hn,hc⟩ := op_bounds p hg (ha _ List.mem_cons_self)
    have hx := ih hn (fun a he v hv => le_trans (ha _ (List.mem_cons_of_mem _ he) _ hv) (by (clear * - ; omega)))
    have hp : 1 ≤ 2^ps.length := Nat.one_le_two_pow
    have hh := ll (show 2*h ≤ 2^ps.length*(2*h) from (by simpa only [one_mul] using Nat.mul_le_mul_right (2*h) hp))
    simp only [List.length_cons,linearCost,pow_succ,Nat.mul_assoc];rw [Nat.succ_mul];(clear * - hc hx hh; omega)
private theorem cost_small (ops : List Op) {m : M} {h : ℕ} (pc : ℕ) (hg : Good h m) (hl : ops.length ≤ 40)
    (ha : ∀ p ∈ ops, ∀ v ∈ literals p, v ≤ h) : linearCost ops m ≤ ops.length*L h pc := by
  apply (cost_aux ops hg ha).trans; apply Nat.mul_le_mul_left
  have u := Nat.mul_le_mul_right h (Nat.pow_le_pow_right (by decide : 0 < 2) hl)
  have := ll (le_trans u (show 2^40*h ≤ 2^40*h+4096+pc by omega)); unfold L;omega
private theorem jump_bound {h pcLimit i dest : ℕ} {m : M} (hi : i ≤ 4096) (hd : dest ≤ pcLimit) (hg : Good h m) : jc i dest m ≤ L h pcLimit := by
  have a := ll (show i ≤ 2^40*h+4096+pcLimit by omega); have b := ll (show dest ≤ 2^40*h+4096+pcLimit by omega)
  have c := ll (show m i ≤ 2^40*h+4096+pcLimit by have := hg i; norm_num <;> (clear * - this; omega));unfold L jc;(clear * - a b c; omega)

abbrev scratch (i : ℕ) := i < 160 ∨ 179 < i
def Frame (m w : M) (d len : ℕ) := ∀ i, scratch i → (i < d ∨ d+len ≤ i) → w i=m i
def byte (j : ℕ) : ℕ := (digitCode (j/9))[j%9]?.getD 0
def table (m : M) := ∀ j < 144, m (2048+j) = byte j
private theorem digitsOK : ∀ a : Fin 16, (digitCode a).length = 9 ∧ ∀ v ∈ digitCode a,v ≤ 3 := by
  intro a
  have cards : ∀ (c x v : Fin 3), (localChoice c x v).card = 2 := fun c x v => TriangleCover.local_valid (c,x) v
  let s := TriangleCover.Words.seedAt a
  have hlen (l : List (Fin 3)) : (l.flatMap (fun v => twoListsCode.vertexList (localChoice s.1 s.2 v))).length = 3*l.length := by
    induction l with
    | nil => rfl
    | cons v vs ih => simp only [cards, implies_true, twoListsCode.vertexList, List.length_flatMap, List.length_cons, List.length_map, length_sort, Nat.reduceAdd, List.map_const', List.sum_replicate, smul_eq_mul, List.flatMap_cons, List.cons_append, List.length_append] at *;omega
  constructor
  · simpa [digitCode,s] using hlen (List.finRange 3)
  · intro x hx; rcases List.mem_flatMap.mp hx with ⟨v,_,hv⟩
    change x ∈ _ :: _ at hv; rcases List.mem_cons.mp hv with eq | hi
    · simpa [eq,cards]
    · rcases List.mem_map.mp hi with ⟨f,_,rfl⟩; have := f.isLt;(clear * - this; omega)
private theorem byte_le {j : ℕ} (hj : j < 144) : byte j ≤ 3 := by
  have du := digitsOK ⟨j/9,by omega⟩
  have h : j%9 < (digitCode (j/9)).length := by simpa [du.1] using (Nat.mod_lt j (by decide : 0 < 9))
  unfold byte; rw [List.getElem?_eq_getElem h]; exact du.2 _ (List.getElem_mem _)
private theorem digitLength (w : ℕ) : (digitCode (w%16)).length = 9 := (digitsOK ⟨w%16,Nat.mod_lt _ (by decide)⟩).1
private theorem table_span (m : M) (ht : table m) (w : ℕ) : Span m (2048+9*(w%16)) (digitCode (w%16)) := by
  have aux (xs : List ℕ) (p : ℕ) (hh : ∀ j (h : j < xs.length), m (p+j)=xs[j]) : Span m p xs := by
    induction xs generalizing p with
    | nil => trivial
    | cons a xs ih =>
      refine ⟨?_, ih _ ?_⟩
      · have h0 := hh 0 (by simp only [List.length_cons, lt_add_iff_pos_left, Order.lt_add_one_iff, zero_le]); change m (p+0)=a at h0; simpa using h0
      · intro j hj;have h1 := hh (j+1) (by simpa using hj); change m (p+(j+1)) = xs[j] at h1;simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h1
  apply aux; intro j hj
  have h9 : j < 9 := (digitLength w) ▸ hj
  rw [Nat.add_assoc, ht _ (by omega)]
  simp only [byte, show (9 * (w % 16) + j) / 9 = w % 16 by omega, show (9 * (w % 16) + j) % 9 = j by omega, List.getElem?_eq_getElem hj, Option.getD_some]

def installed (m : M) (k : ℕ) := fun i => if 2048 ≤ i ∧ i < 2048+k then byte (i-2048) else m i
def instOps (k : ℕ) : List Op := (List.range k).map (fun i => .const (2048+i) (byte i))
def install := linear (instOps 144)
private theorem inst_view (m : M) (k : ℕ) : (instOps k).foldl (fun w op => op.exec w) m = installed m k := by
  induction k with
  | zero => funext i; simp only [instOps, List.range_zero, List.map_nil, List.foldl_nil, installed, add_zero, right_eq_ite_iff, isEmpty_Prop, not_and, not_lt, imp_self, IsEmpty.forall_iff]
  | succ k ih =>
    simp only [instOps,List.range_succ,List.map_append,List.map_cons,List.map_nil,List.foldl_append,List.foldl_cons,List.foldl_nil] at *;rw [ih]; funext i
    simp only [exec_const,Function.update_apply,installed]; split <;> rename_i hh
    · subst i;simp only [le_add_iff_nonneg_right, zero_le, add_lt_add_iff_left, lt_add_iff_pos_right, Order.lt_one_iff, and_self, ↓reduceIte, add_tsub_cancel_left]
    · split <;> split <;> simp_all <;> omega
private theorem inst_cost (k pc h : ℕ) (H : 4096 ≤ h) (hk : k ≤ 144) (m : M) : linearCost (instOps k) m ≤ k*L h pc := by
  suffices Hgen : ∀ (l : List ℕ), (∀ z ∈ l,z < 144) → ∀ m : M, linearCost (l.map (fun i => Op.const (2048+i) (byte i))) m ≤ l.length * L h pc by
    simpa [instOps] using Hgen (List.range k) (by intro z hz;have := List.mem_range.mp hz;omega) m
  intro l;induction l with
  | nil => simp [linearCost]
  | cons z zs ih =>
    intro hz m; have hzien := hz z List.mem_cons_self; have hval := byte_le hzien
    have hcost := (Op.const (2048+z) (byte z)).cost_le m (K:=logLen (2^40*h+4096+pc)) (by intro x hx;apply ll;simp only [Op.words, List.mem_cons, List.not_mem_nil, or_false] at hx;rcases hx with rfl|rfl <;> omega)
    have ht := ih (fun y hy => hz _ (List.mem_cons_of_mem _ hy)) ((Op.const (2048+z) (byte z)).exec m)
    simp only [List.map_cons,linearCost,List.length_cons,Nat.succ_mul];unfold L at *;(clear * - hcost ht; omega)

theorem run_install {h : ℕ} (H : 4096 ≤ h) (pc : ℕ) (m : M) (hg : Good h m) : table (installed m 144) ∧ Good h (installed m 144) ∧
    (∀ i, i < 2048 ∨ 2192 ≤ i → installed m 144 i = m i) ∧ Runs install pc m (installed m 144) (144*L h pc) := by
  refine ⟨fun j hj => by simp only [installed, le_add_iff_nonneg_right, zero_le, Nat.reduceAdd, show 2048 + j < 2048 + 144 by omega, and_self, ↓reduceIte, add_tsub_cancel_left],?_,?_,?_⟩
  · intro i; unfold installed; split;next h => have := byte_le (j:=i-2048) (by omega);omega
    exact hg _
  · intro i hi;simp only [installed, Nat.reduceAdd, ite_eq_right_iff, and_imp];omega
  · have hh := linear_runs (instOps 144) pc m;rw [inst_view] at hh;exact hh.weaken (inst_cost 144 _ _ H (by decide) _)
end TriangleRelocate
namespace TriangleRelocate
open TriangleRAM TriangleEmit TriangleIntegration MinrankTW
private def cpOps : List Op := [.load 171 166,.store 162 171,.add 166 166 169,.add 162 162 169]
private def vcp (m : M) := cpOps.foldl (fun w a => a.exec w) m
private abbrev intact (i : ℕ) := i ≠ 162 ∧ i ≠ 166 ∧ i ≠ 171
private theorem vcp_effect {m : M} (hg : 4096 ≤ m 162) (ho : m 169=1) (hs : 2048 ≤ m 166) :
    vcp m 162=m 162+1 ∧ vcp m 166=m 166+1 ∧ vcp m 171=m (m 166) ∧ vcp m (m 162)=m (m 166) ∧
    ∀ i,intact i → i ≠ m 162 → vcp m i=m i := by
  have h₁ : m 162 ≠ 162 := by omega
  have h₂ : m 162 ≠ 166 := by omega
  have h₃ : m 162 ≠ 169 := by omega
  have h₄ : m 162 ≠ 171 := by omega
  simp only [vcp, cpOps, List.foldl_cons, exec_load, exec_store, ne_eq, Nat.reduceEqDiff, not_false_eq_true, Function.update_of_ne, Function.update_self, exec_add, Ne.symm h₂, Ne.symm h₃, ho, Ne.symm h₁, List.foldl_nil, Nat.add_left_cancel_iff, Ne.symm h₄, h₁, h₂, Function.update_apply, and_imp, true_and]; intro i a b c d; simp only [a, ↓reduceIte, b, d, c]
private def cp : ℕ → Cmd
  | 0 => .skip
  | n+1 => .seq (linear cpOps) (cp n)
private theorem cp_run (xs : List ℕ) (pc pcMax h src dst : ℕ) (m : M) (G : Good h m) (H : 4096 ≤ h)
    (hd : 4096 ≤ dst) (hs : 2048 ≤ src) (bound : src+xs.length ≤ dst) (hh : dst+xs.length ≤ h)
    (ms : m 166=src) (md : m 162=dst) (ho : m 169=1) (data : Span m src xs) :
    ∃ w, Good h w ∧ w 162=dst+xs.length ∧ w 166=src+xs.length ∧ Span w dst xs ∧
    (∀ i,intact i → (i < dst ∨ dst+xs.length ≤ i) → w i=m i) ∧ Runs (cp xs.length) pc m w (4*xs.length*L h pcMax) := by
  induction xs generalizing pc m src dst with
  | nil => exact ⟨m,G,by simpa using md,by simpa using ms,trivial,fun _ _ _ => rfl,by simpa [cp] using skip_runs pc m⟩
  | cons x xs ih =>
    obtain ⟨hdst,hsrc,hv,hdval,fr⟩ := vcp_effect (m:=m) (by (clear * - hd md; omega) ) ho (by (clear * - hs ms; omega) )
    obtain ⟨head,tail⟩ := data
    have he : m (m 166)=x := ms ▸ head
    have bound' : src+1+xs.length ≤ dst+1 := by simp only [List.length_cons] at bound;(clear * - bound ms md hdst hsrc; omega)
    have hh' : dst+1+xs.length ≤ h := by simp only [List.length_cons] at hh; (clear * - hh md hdst; omega)
    have G' : Good h (vcp m) := by
      intro i;by_cases a:i=162;· rw [a,hdst,md];(clear * - hh md hdst hh'; omega)
      by_cases b:i=166;· rw [b,hsrc,ms];(clear * - ms md hdst hsrc bound' hh'; omega)
      by_cases c:i=171;· rw [c,hv];exact G _
      by_cases d:i=m 162;· rw [d,hdval];exact G _
      rw [fr i ⟨a,b,c⟩ d];exact G _
    obtain ⟨w,Gw,dw,sw,span,fw,run⟩ := ih (pc:=pc+(linear cpOps).size) (m:=vcp m) (src:=src+1) (dst:=dst+1) G'
      (by (clear * - hd md hdst; omega) ) (by (clear * - hs ms hsrc; omega) ) bound' hh' (by (clear * - ms hsrc; omega) ) (by (clear * - md hdst; omega) ) ((fr _ (by decide) (by (clear * - hd md hdst; omega) )).trans ho)
      (span_ext tail (by intro i hi hj; exact (fr i ⟨by (clear * - hs ms hsrc hi; omega),by (clear * - hs ms hsrc hi; omega),by (clear * - hs ms hsrc hi; omega)⟩ (by simp only [List.length_cons] at bound; (clear * - bound ms md hdst hsrc hj; omega))).symm))
    refine ⟨w,Gw,by simp only [List.length_cons];(clear * - md hdst dw; omega),by simp only [List.length_cons];(clear * - ms hsrc sw; omega),⟨?_,span⟩,?_,?_⟩
    · rw [fw _ ⟨by (clear * - hd md hdst dw; omega),by (clear * - hd md hdst dw; omega),by (clear * - hd md hdst dw; omega)⟩ (Or.inl (by (clear * - ; omega) )),← md,hdval,he]
    · intro i clean hz; simp only [List.length_cons] at hz
      rw [fw i clean (by (clear * - md hdst dw hz; omega) ), fr i clean (by (clear * - md hdst dw hz; omega) )]
    · have cb := cost_small cpOps (m:=m) pcMax G (by decide) (fun p hp x hx => (show ∀ q ∈ cpOps, ∀ y ∈ literals q,y ≤ 4096 by decide) _ hp _ hx |>.trans H)
      apply (seq_runs (linear_runs cpOps pc m) run).weaken
      simp only [List.length_cons]; change linearCost cpOps m ≤ 4*L h pcMax at cb; rw [Nat.mul_succ,Nat.add_mul];(clear * - cb; omega)

private def peelOps : List Op := [.half 167 164,.half 167 167,.half 167 167,.half 167 167,
  .add 168 167 167,.add 168 168 168,.add 168 168 168,.add 168 168 168,.sub 168 164 168,
  .add 166 168 168,.add 166 166 166,.add 166 166 166,.add 166 166 168,.add 166 166 170,
  .add 164 167 15,.sub 165 165 169]
private def peelM (m : M) := peelOps.foldl (fun w a => a.exec w) m
private theorem peel_view (m : M) (z : m 15=0) (one : m 169=1) (base : m 170=2048) :
    peelM m 164=m 164/16 ∧ peelM m 165=m 165-1 ∧ peelM m 166=2048+9*(m 164%16) ∧
    peelM m 167=m 164/16 ∧ peelM m 168=m 164%16 ∧ ∀ i, (i < 164 ∨ 168 < i) → peelM m i=m i := by
  simp only [peelM, peelOps, List.foldl_cons, exec_half, Function.update_self, Nat.div_div_eq_div_mul, Nat.reduceMul, Function.update_idem, exec_add, exec_sub, ne_eq, Nat.reduceEqDiff, not_false_eq_true, Function.update_of_ne, base, Nat.succ_ne_self, z, add_zero, one, List.foldl_nil, Function.update_apply, true_and]; constructor
  · omega
  · constructor
    · omega
    · intro i hi; split_ifs <;> omega
private def peeled := Cmd.seq (linear peelOps) (cp 9)
private def inner := Cmd.whileNZ 165 peeled
private theorem expand_length (k w : ℕ) : (expandWord k w).length=9*k := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih => simp only [expandWord, List.length_append, digitLength, ih, Nat.mul_succ, Nat.add_comm, Nat.add_left_cancel_iff]
private theorem step_digit (m : M) {pc mx h d : ℕ} (G : Good h m) (H : 4096 ≤ h) (D : 4096 ≤ d) (finish : d+9 ≤ h)
    (z : m 15=0) (one : m 169=1) (base : m 170=2048) (dst : m 162=d) (ht : table m) :
    ∃ v, Good h v ∧ v 162=d+9 ∧ v 164=m 164/16 ∧ v 165=m 165-1 ∧ Span v d (digitCode (m 164%16)) ∧
      (∀ i, (i < 162 ∨ i=163 ∨ i=169 ∨ i=170 ∨ 171 < i) → (i < d ∨ d+9 ≤ i) → v i=m i) ∧ Runs peeled pc m v (52*L h mx) := by
  obtain ⟨a,b,c,e,f,fr⟩ := peel_view m z one base
  have Ht : table (peelM m) := fun j hj => (fr _ (Or.inr (by (clear * - hj; omega) ))).trans (ht _ hj)
  have G' : Good h (peelM m) := by
    intro i; by_cases hi : i < 164 ∨ 168 < i
    · rw [fr i hi];exact G i
    · push_neg at hi;obtain ⟨hlo,hhi⟩:=hi;interval_cases i <;> simp only [a,b,c,e,f] <;> first | exact (Nat.div_le_self ..).trans (G _) | exact (Nat.sub_le ..).trans (G _) | (clear * - H e f; omega)
  let xs := digitCode (m 164%16); have len : xs.length=9 := digitLength _
  obtain ⟨v,Gv,dv,sv,span,fv,run⟩ := cp_run xs (pc+(linear peelOps).size) mx h (2048+9*(m 164%16)) d (peelM m) G' H D
    (by (clear * - e f; omega) ) (by rw [len];omega) (by (clear * - finish dst len; omega) ) c ((fr 162 (by decide)).trans dst) ((fr _ (by decide)).trans one) (table_span _ Ht _)
  rw [len] at dv run fv
  refine ⟨v,Gv,dv,(fv 164 (by decide) (Or.inl (by (clear * - D dst dv; omega) ))).trans a,(fv 165 (by decide) (Or.inl (by (clear * - D dst dv; omega) ))).trans b,span,?_,?_⟩
  · intro i hi hh;rw [fv _ ⟨by (clear * - D dst dv hi hh; omega),by (clear * - D dst dv hi hh; omega),by (clear * - D dst dv hi hh; omega)⟩ hh,fr i (by (clear * - D dst dv hi hh; omega) )]
  · have cb := cost_small peelOps mx G (by decide) (fun p hp x hx => (show ∀ q ∈ peelOps, ∀ y ∈ literals q,y ≤ 4096 by decide) _ hp _ hx |>.trans H)
    apply (seq_runs (linear_runs peelOps pc m) run).weaken
    change linearCost peelOps m ≤ 16*L h mx at cb;(clear * - cb; omega)
end TriangleRelocate
namespace TriangleRelocate
open TriangleRAM TriangleEmit TriangleIntegration MinrankTW
private abbrev calm (i : ℕ) := (i < 162 ∨ i=163 ∨ i=169 ∨ i=170 ∨ 171 < i)
private theorem run_inner (k : ℕ) {pc mx h d : ℕ} (m : M) (G : Good h m) (H : 4096 ≤ h) (D : 4096 ≤ d)
    (finish : d+9*k ≤ h) (pcm : pc+inner.size ≤ mx) (z : m 15=0) (one : m 169=1) (base : m 170=2048)
    (dst : m 162=d) (cnt : m 165=k) (ht : table m) :
    ∃ v, Good h v ∧ v 162=d+9*k ∧ Span v d (expandWord k (m 164)) ∧
      (∀ i, calm i → (i < d ∨ d+9*k ≤ i) → v i=m i) ∧ Runs inner pc m v ((54*k+1)*L h mx) := by
  induction k generalizing m d with
  | zero =>
    refine ⟨m,G,by simpa using dst,trivial,fun _ _ _ => rfl,?_⟩
    simpa [inner] using (while_zero (b:=peeled) (pc:=pc) cnt).weaken (jump_bound (i:=165) (by decide) pcm G)
  | succ k ih =>
    obtain ⟨v,Gv,dv,qv,kv,sp,fr,run⟩ := step_digit (mx:=mx) (pc:=pc+1) m G H D (by (clear * - finish dst cnt; omega) ) z one base dst ht
    have hf (i : ℕ) (hi : calm i) (hj : i < d ∨ d+9 ≤ i) := fr i hi hj
    have vz := (hf 15 (by decide) (Or.inl (by (clear * - D dst dv; omega) ))).trans z
    have Ht : table v := fun j hj => (hf _ (Or.inr (Or.inr (Or.inr (Or.inr (by (clear * - hj; omega) ))))) (Or.inl (by (clear * - D dst dv hj; omega) ))).trans (ht _ hj)
    obtain ⟨w,Gw,dw,sw,fw,rr⟩ := ih (m:=v) (d:=d+9) Gv (by (clear * - D dst dv; omega) ) (by (clear * - finish dst cnt dv; omega) ) vz
      ((hf _ (by decide) (Or.inl (by (clear * - D dst dv; omega) ))).trans one) ((hf _ (by decide) (Or.inl (by (clear * - D dst dv; omega) ))).trans base) dv (by (clear * - cnt kv; omega) ) Ht
    refine ⟨w,Gw,by (clear * - dst cnt dv dw; omega),?_,?_,?_⟩
    · rw [expandWord,span_append,digitLength]; refine ⟨span_ext sp ?_,by simpa [qv] using sw⟩
      intro i hl hu; rw [digitLength] at hu; exact (fw _ (Or.inr (Or.inr (Or.inr (Or.inr (by (clear * - D dst cnt dv dw hl hu; omega) ))))) (Or.inl (by (clear * - hu; omega) ))).symm
    · intro i hi hj; rw [fw _ hi (by (clear * - dst cnt dv dw hj; omega) ), hf _ hi (by (clear * - dst cnt dv dw hj; omega) )]
    · have hh := while_step (pc:=pc) (by (clear * - cnt; omega)  : m 165 ≠ 0) vz run rr
      have hj := jump_bound (i:=165) (by decide) pcm G
      have hb := jump_bound (i:=15) (dest:=pc) (by decide) (by (clear * - pcm; omega)  : pc ≤ mx) Gv
      apply hh.weaken; change jc 165 (pc+inner.size) m + _ + _ + _ ≤ _
      linarith only [hj,hb]

private def setupOps : List Op := [.load 164 160,.add 165 163 15,.const 169 1,.const 170 2048,.add 160 160 169,.sub 161 161 169]
private def setupM (m : M) := setupOps.foldl (fun w a=>a.exec w) m
private def oneRow := Cmd.seq (linear setupOps) inner
def encode := Cmd.whileNZ 161 oneRow
private theorem setup_view (m : M) (z : m 15=0) : setupM m 160=m 160+1 ∧ setupM m 161=m 161-1 ∧
    setupM m 164=m (m 160) ∧ setupM m 165=m 163 ∧ setupM m 169=1 ∧ setupM m 170=2048 ∧
    ∀ i,(i ≠ 160 ∧ i ≠ 161 ∧ i ≠ 164 ∧ i ≠ 165 ∧ i ≠ 169 ∧ i ≠ 170) → setupM m i=m i := by
  simp only [setupM,setupOps,List.foldl_cons,List.foldl_nil,exec_const,exec_add,exec_sub,exec_load,Function.update_apply]; norm_num [z] <;> intros <;> split_ifs <;> grind
theorem encode_runs (ws : List ℕ) (pc h k s d : ℕ) (m : M) (H : 4096 ≤ h) (G : Good h m)
    (S : 4096 ≤ s) (D : 4096 ≤ d) (se : s+ws.length ≤ h) (de : d+9*k*ws.length ≤ h)
    (disj : s+ws.length ≤ d ∨ d+9*k*ws.length ≤ s) (z : m 15=0) (src : m 160=s) (cnt : m 161=ws.length) (dst : m 162=d)
    (width : m 163=k) (ht : table m) (data : Span m s ws) :
    ∃ w, Good h w ∧ Frame m w d (9*k*ws.length) ∧ Span w d (ws.flatMap (expandWord k)) ∧
    w 160 = s+ws.length ∧ w 162=d+9*k*ws.length ∧ w 163=k ∧
    Runs encode pc m w (((54*k+9)*ws.length+1)*L h (pc+encode.size)) := by
  let mx := pc+encode.size
  induction ws generalizing s d m with
  | nil =>
    refine ⟨m,G,fun _ _ _=>rfl,trivial,by simpa using src,by simpa using dst,width,?_⟩
    simpa [encode] using (while_zero (b:=oneRow) (pc:=pc) cnt).weaken (jump_bound (i:=161) (by decide) (le_rfl (a:=pc+encode.size)) G)
  | cons x xs ih =>
    simp only [List.length_cons,Nat.mul_succ] at cnt se de disj ⊢
    obtain ⟨head,tail⟩ := data
    obtain ⟨a,b,c,e,f,g,fr⟩ := setup_view m z
    let v := setupM m
    have vf (i : ℕ) (hi : scratch i) : v i=m i := fr _ (by unfold scratch at hi;(clear * - hi; omega))
    have Gv : Good h v := by
      intro i;by_cases i1 : i=160;· subst i;change setupM m 160 ≤ h;(clear * - se src cnt a; omega)
      by_cases i2 : i=161;· subst i;change setupM m 161 ≤ h;(clear * - S se src cnt a b i1; omega)
      by_cases i3 : i=164;· subst i;change setupM m 164 ≤ h;rw [c];exact G _
      by_cases i4 : i=165;· subst i;change setupM m 165 ≤ h;rw [e];exact G _
      by_cases i5 : i=169;· subst i;change setupM m 169 ≤ h;(clear * - D de dst width e f; omega)
      by_cases i6 : i=170;· subst i;change setupM m 170 ≤ h;(clear * - D de dst width e g; omega)
      rw [show v i=m i from fr _ ⟨i1,i2,i3,i4,i5,i6⟩];exact G _
    have vx : v 164=x := c.trans (src ▸ head)
    have Ipc : pc+1+(linear setupOps).size + inner.size ≤ mx := by dsimp [mx,encode,oneRow,Cmd.size];(clear * - ; omega)
    obtain ⟨u,Gu,du,su,fu,ru⟩ := run_inner k (pc:=pc+1+(linear setupOps).size) (mx:=mx) v Gv H D (by (clear * - de dst width e; omega) ) Ipc
      ((vf _ (by decide)).trans z) f g ((fr _ (by decide)).trans dst) (e.trans width)
      (fun j hj => (vf _ (Or.inr (by (clear * - hj; omega) ))).trans (ht _ hj))
    rw [vx] at su
    have uh (i : ℕ) (hi : scratch i) (hh : i < d ∨ d+9*k ≤ i) : u i = m i :=
      (fu _ (by unfold scratch at hi; unfold calm;(clear * - D dst width e du hi hh; omega)) hh).trans (vf _ hi)
    have u160 := (fu 160 (by decide) (Or.inl (by (clear * - D dst width e du; omega) ))).trans a
    have u161 := (fu 161 (by decide) (Or.inl (by (clear * - D dst width e du; omega) ))).trans b
    have u163 := (fu 163 (by decide) (Or.inl (by (clear * - D dst width e du; omega) ))).trans ((fr _ (by decide)).trans width)
    have uz := (uh 15 (by decide) (Or.inl (by (clear * - D dst width e du u163; omega) ))).trans z
    have tail' : Span u (s+1) xs := span_ext tail (by intro i hl hu;exact (uh _ (Or.inr (by (clear * - S src a u160 hl; omega) )) (by omega)).symm)
    obtain ⟨w,Gw,fw,sw,w160,w162,w163,rw'⟩ := ih (s:=s+1) (d:=d+9*k) (m:=u) Gu (by (clear * - S src a u160; omega) ) (by (clear * - D dst width e du u163; omega) ) (by (clear * - se src cnt a u160; omega) ) (by (clear * - de dst width e du; omega) ) (by (clear * - disj src cnt dst width a e du u160 u161 u163; omega) )
      uz (by (clear * - src a u160; omega) ) (by (clear * - cnt u161; omega) ) du u163 (fun j hj => (uh _ (Or.inr (by (clear * - hj; omega) )) (Or.inl (by (clear * - D dst width e du u163 hj; omega) ))).trans (ht _ hj)) tail'
    refine ⟨w,Gw,?_,?_,by (clear * - src cnt a u160 w160; omega),by (clear * - dst width e du w162; omega),w163,?_⟩
    · intro i hi hh;rw [fw _ hi (by (clear * - dst width e du u163 w162 w163 hh; omega) ), uh _ hi (by (clear * - dst width e du u163 w162 w163 hh; omega) )]
    · change Span w d (expandWord k x ++ xs.flatMap (expandWord k));rw [span_append,expand_length];refine ⟨span_ext su ?_,sw⟩
      intro i hl hu;rw [expand_length] at hu;exact (fw _ (Or.inr (by (clear * - D dst width e du u163 w163 hl; omega) )) (Or.inl (by (clear * - hu; omega) ))).symm
    · have cb := cost_small setupOps mx G (by decide) (fun p hp x hx => (show ∀ q ∈ setupOps, ∀ y ∈ literals q,y ≤ 4096 by decide) _ hp _ hx |>.trans H)
      have sr := seq_runs (linear_runs setupOps (pc+1) m) ru
      change Runs oneRow (pc+1) m u _ at sr; have hh := while_step (pc:=pc) (by (clear * - src cnt a u160 w160; omega)  : m 161 ≠ 0) uz sr rw'
      have j := jump_bound (i:=161) (by decide) (show pc+encode.size ≤ mx by rfl) G
      have jb := jump_bound (i:=15) (dest:=pc) (by decide) (by dsimp [mx];(clear * - ; omega) : pc ≤ mx) Gu
      change linearCost setupOps m ≤ 6*L h mx at cb
      apply hh.weaken; change jc 161 (pc+encode.size) m + (linearCost setupOps m+(54*k+1)*L h mx) + jc 15 pc u + (((54*k+9)*xs.length+1)*L h mx) ≤ (((54*k+9)*xs.length+(54*k+9)+1)*L h mx)
      rw [show (54*k+9)*xs.length+(54*k+9)+1 = ((54*k+9)*xs.length+1)+(54*k+9) by (clear * - ; omega),Nat.add_mul]; linarith only [cb,j,jb]
end TriangleRelocate
namespace TriangleRelocate
open TriangleRAM TriangleEmit TriangleIntegration TriangleCover MinrankTW

def encoder := Cmd.seq install encode

theorem bit_charge (pc h : ℕ) : L h pc ≤ 40*charge pc h := by
  let X := pc+2*h+64
  have ha : X < 2^X.size := Nat.size_le.mp (le_rfl (a:=X.size))
  have hb : 2^40*h+4096+pc < 2^(X.size+40) := by
    rw [pow_add]; norm_num at *; dsimp [X] at *;omega
  have hc := Nat.size_le.mpr hb
  change 8*((2^40*h+4096+pc).size+1+1) ≤ 40*(10*(X.size+1+1)); omega




theorem encode_table (pc h k s d : ℕ) (m : M) (H : 4096 ≤ h) (G : Good h m)
    (S : 4096 ≤ s) (D : 4096 ≤ d) (se : s+(Words.table k).length ≤ h) (de : d+9*k*(Words.table k).length ≤ h)
    (disj : s+(Words.table k).length ≤ d ∨ d+9*k*(Words.table k).length ≤ s)
    (z : m 15=0) (src : m 160=s) (cnt : m 161=(Words.table k).length) (dst : m 162=d)
    (width : m 163=k) (data : Span m s (Words.table k)) :
    ∃ w, Good h w ∧ (∀ i, scratch i → (i < 2048 ∨ 2192 ≤ i) → (i < d ∨ d+9*k*(Words.table k).length ≤ i) → w i=m i) ∧
      Span w d (localRows k).flatten ∧ w 160=s+(Words.table k).length ∧ w 162=d+9*k*(Words.table k).length ∧ w 163=k ∧
      Runs encoder pc m w ((145+(54*k+9)*(Words.table k).length)*40*charge (pc+encoder.size) h) := by
  obtain ⟨ht,Gv,fr,run⟩ := run_install H pc m G
  have H0 (i : ℕ) (hi : i < 2048) : installed m 144 i=m i := fr _ (Or.inl hi)
  obtain ⟨w,Gw,fw,output,a,b,c,rr⟩ := encode_runs (Words.table k) (pc+install.size) h k s d (installed m 144) H Gv S D se de disj
    ((H0 _ (by decide)).trans z) ((H0 _ (by decide)).trans src) ((H0 _ (by decide)).trans cnt)
    ((H0 _ (by decide)).trans dst) ((H0 _ (by decide)).trans width) ht
    (span_ext data (by intro i hi hj;exact (fr _ (Or.inr (by (clear * - S src hi; omega) ))).symm))
  have out : (Words.table k).flatMap (expandWord k) = (localRows k).flatten := by rw [← raw_table,List.flatMap_def]
  rw [out] at output
  refine ⟨w,Gw,fun i hr hc ho => (fw i hr ho).trans (fr i hc),output,a,b,c,?_⟩
  have pcEq : pc+install.size+encode.size = pc+encoder.size := by simp only [Nat.add_assoc, encoder, Cmd.size, Nat.add_left_cancel_iff]
  rw [pcEq] at rr
  have low : L h pc ≤ L h (pc+encoder.size) := by unfold L;gcongr;apply ll;(clear * - ; omega)
  have B := bit_charge (pc+encoder.size) h
  have lower := Nat.mul_le_mul_left 144 (low.trans B)
  have upper := Nat.mul_le_mul_left ((54*k+9)*(Words.table k).length+1) B
  apply (seq_runs run rr).weaken; linarith only [lower,upper]

end TriangleRelocate
namespace TriangleRelocate
open TriangleCover TriangleCover.Words TriangleEmit
private theorem fuel_len (k t : ℕ) (rows : List ℕ) : (passes k t rows).1.length ≤ t := by
  induction t generalizing rows with
  | zero => rfl
  | succ t ih => cases rows with
    | nil => simp only [passes, List.length_nil, le_add_iff_nonneg_left, zero_le]
    | cons x xs => simp only [passes,List.length_cons,Nat.add_le_add_iff_right]; exact ih _




theorem units_poly {n k : ℕ} (hk : k ≤ (n+2).size) :
    (145+(54*k+9)*(Words.table k).length)*40 ≤ 53680*(4*(n+1))^6 := by
  let x := 4*(n+1)
  have hx : 1 ≤ x := by dsimp [x];omega
  have hs : 0 < (n+2).size := Nat.size_pos.mpr (by omega)
  have h0 := Nat.lt_size.mp (show (n+2).size-1 < (n+2).size by omega)
  have h2 : 2^k ≤ x := calc
    _ ≤ 2^(n+2).size := Nat.pow_le_pow_right (by decide) hk
    _ = 2^((n+2).size-1)*2 := by rw [← pow_succ];congr 1;omega
    _ ≤ x := by dsimp [x];omega
  have hc : k ≤ x := (Nat.lt_two_pow_self (n:=k)).le.trans h2
  have h9 : 9^k ≤ x^4 := calc
    _ ≤ (2^4)^k := Nat.pow_le_pow_left (by decide) k
    _ = (2^k)^4 := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
    _ ≤ _ := Nat.pow_le_pow_left h2 _
  have hb : (Words.table k).length ≤ 19*x^5 := (fuel_len _ _ _).trans (calc
    9^k*(18*k)+1 ≤ x^4*(18*x)+x^5 := by gcongr;exact one_le_pow₀ hx
    _ = _ := by ring)
  have ht : 54*k+9 ≤ 63*x := by (clear * - hx hc; omega)
  have hprod := Nat.mul_le_mul ht hb
  have he : (63*x)*(19*x^5)=1197*x^6 := by ring
  have h₁ : 1 ≤ x^6 := one_le_pow₀ hx
  rw [he] at hprod; change _ ≤ 53680*x^6;(clear * - hprod h₁; omega)

end TriangleRelocate
namespace TriangleMeta
open TriangleRAM MinrankTW TriangleEmit
abbrev Ix := Fin 16
abbrev Rg := Ix → ℕ
abbrev Mem := TriangleRAM.Mem
abbrev good (m : Mem) (N : ℕ) := ∀ i, m i ≤ N
abbrev rb (r : Rg) (N : ℕ) := ∀ i, r i ≤ N
def idx (i : Ix) := 180+i.val
def embed (r : Rg) (m : Mem) (x : ℕ) := if h : 180 ≤ x ∧ x < 196 then r ⟨x-180,by omega⟩ else m x
@[simp] theorem reg_read (r : Rg) (m : Mem) (i : Ix) : embed r m (idx i) = r i := by have h := i.isLt; simp only [embed, idx, le_add_iff_nonneg_right, zero_le, show 180 + i.val < 196 by omega, and_self, ↓reduceDIte, add_tsub_cancel_left, Fin.eta]
theorem reg_out {r : Rg} {m : Mem} {x : ℕ} (h : x < 180 ∨ 196 ≤ x) : embed r m x=m x := by simp only [embed, show ¬(180 ≤ x ∧ x < 196) by omega, ↓reduceDIte]
theorem reg_update (r : Rg) (m : Mem) (i : Ix) (v : ℕ) :
    Function.update (embed r m) (idx i) v = embed (Function.update r i v) m := by
  funext a; by_cases ha : a=idx i
  · subst a; simp
  · rw [Function.update_of_ne ha]; unfold embed;split
    · rename_i h; rw [Function.update_of_ne]; intro he; apply ha; have := congrArg Fin.val he; unfold idx;dsimp at this;omega
    · rfl
private theorem heap_update (r : Rg) (m : Mem) {p : ℕ} (hp : 196 ≤ p) (v : ℕ) :
    Function.update (embed r m) p v=embed r (Function.update m p v) := by
  funext a;by_cases ha:a=p
  · subst a; rw [reg_out (Or.inr hp)];simp only [Function.update_self]
  · rw [Function.update_of_ne ha];unfold embed;split
    · rfl
    · rw [Function.update_of_ne ha]
def scale (pc N : ℕ) := 10 * (logLen (pc+2*N+300)+1)
def Sim (s : Cmd) (m w : Mem) (k N : ℕ) := ∀ pc, Runs s pc m w (k*scale (pc+s.size) N)
private theorem monoL {a b : ℕ} (h : a ≤ b) : logLen a ≤ logLen b := Nat.succ_le_succ (Nat.size_le_size h)
private theorem monoS {a b N : ℕ} (h : a ≤ b) : scale a N ≤ scale b N := by unfold scale;gcongr;exact monoL (by omega)
private theorem ts {a b m m' m'' k l N} (ha : Sim a m m' k N) (hb : Sim b m' m'' l N) :
    Sim (.seq a b) m m'' (k+l) N := by
  intro pc; apply (seq_runs (ha pc) (hb _)).weaken
  simp only [Cmd.size, Nat.add_assoc] at *; rw [Nat.add_mul]; gcongr;apply monoS;(clear * - ; omega)
private theorem tskip {m N} : Sim .skip m m 0 N := by intro pc; simpa using skip_runs pc m
private theorem tOp (op : Op) {m N} (hv : ∀ x ∈ op.words m,x ≤ 2*N+300) : Sim (.op op) m (op.exec m) 1 N := by
  intro pc;apply (op_runs op pc m).weaken;have hh := op.cost_le m (K:=logLen (pc+(.op op : Cmd).size+2*N+300)) (fun x hx => monoL (by have := hv x hx;omega));unfold scale;omega
private theorem tj {m : Mem} {i target pc N : ℕ} (hi : i ≤ 200) (ha : target ≤ pc) (hv : m i ≤ N) : jc i target m ≤ scale pc N := by
  have hu := monoL (by omega : i ≤ pc+2*N+300);have hw:=monoL (by omega : target ≤ pc+2*N+300);have hv' :=monoL (by omega : m i ≤ pc+2*N+300);unfold jc scale;(clear * - hu hw hv'; omega)
private theorem tend {i b m N} (hi : i ≤ 200) (hz : m i=0) : Sim (.whileNZ i b) m m 1 N := by
  intro pc;apply (while_zero (b:=b) (pc:=pc) hz).weaken;simpa using (tj (N:=N) hi (Nat.le_refl _) (by omega))
private theorem tloop {i b m m' m'' k l N} (hi:i≤200) (hn:m i≠0) (hv:m i≤N) (hz:m' 15=0)
    (h:Sim b m m' k N) (ht:Sim (.whileNZ i b) m' m'' l N) : Sim (.whileNZ i b) m m'' (2+k+l) N := by
  intro pc;apply (while_step hn hz (h _) (ht pc)).weaken
  have a := tj (N:=N) hi (Nat.le_refl (pc+(Cmd.whileNZ i b).size)) hv
  have b' := tj (m:=m') (N:=N) (i:=15) (by decide) (Nat.le_add_right pc (Cmd.whileNZ i b).size) (by rw [hz];(clear * - ; omega))
  have c:=monoS (N:=N) (by simp only [Cmd.size];(clear * - ; omega) : pc+1+b.size ≤ pc+(Cmd.whileNZ i b).size)
  have d:=Nat.mul_le_mul_left k c;rw [Nat.add_mul,Nat.add_mul];(clear * - a b' d; omega)
private theorem sc_weak {s m w k l N} (h:Sim s m w k N) (hl:k≤l) : Sim s m w l N := fun pc => (h pc).weaken (Nat.mul_le_mul_right _ hl)
private theorem small (i:Ix) : idx i ≤ 196 := by have:=i.isLt;unfold idx;omega
private theorem op_add (r : Rg) (m : Mem) (i j k : Ix) {N} (hj:r j≤N) (hk:r k≤N) :
    Sim (.op (.add (idx i) (idx j) (idx k))) (embed r m) (embed (Function.update r i (r j+r k)) m) 1 N := by
  have h := tOp (.add (idx i) (idx j) (idx k)) (m:=embed r m) (N:=N) (by simp only [Op.words,List.mem_cons,List.not_mem_nil,or_false,reg_read];intro x h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (small _).trans (by omega) | omega)
  simpa only [exec_add,reg_read,reg_update] using h
private theorem op_sub (r : Rg) (m : Mem) (i j k : Ix) {N} (hj:r j≤N) (hk:r k≤N) :
    Sim (.op (.sub (idx i) (idx j) (idx k))) (embed r m) (embed (Function.update r i (r j-r k)) m) 1 N := by
  have h := tOp (.sub (idx i) (idx j) (idx k)) (m:=embed r m) (N:=N) (by simp only [Op.words,List.mem_cons,List.not_mem_nil,or_false,reg_read];intro x h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (small _).trans (by omega) | omega)
  simpa only [exec_sub,reg_read,reg_update] using h
private theorem op_const (r : Rg) (m : Mem) (i : Ix) (x : ℕ) {N} (hx : x≤N) :
    Sim (.op (.const (idx i) x)) (embed r m) (embed (Function.update r i x) m) 1 N := by
  have h := tOp (.const (idx i) x) (m:=embed r m) (N:=N) (by simp only [Op.words,List.mem_cons,List.not_mem_nil,or_false];intro a h;rcases h with rfl|rfl <;> first | exact (small _).trans (by omega) | omega)
  simpa only [exec_const,reg_update] using h
private theorem op_store (r : Rg) (m : Mem) (i j : Ix) {N} (hi:196 ≤ r i) (hp:r i≤N) (hv:r j≤N) :
    Sim (.op (.store (idx i) (idx j))) (embed r m) (embed r (Function.update m (r i) (r j))) 1 N := by
  have h := tOp (.store (idx i) (idx j)) (m:=embed r m) (N:=N) (by simp only [Op.words,List.mem_cons,List.not_mem_nil,or_false,reg_read];intro x h;rcases h with rfl|rfl|rfl|rfl <;> first | exact (small _).trans (by omega) | omega)
  simpa only [exec_store,reg_read,heap_update _ _ hi] using h
end TriangleMeta
namespace TriangleMeta
open TriangleRAM MinrankTW TriangleEmit
private theorem upd_rb {r : Rg} {N} (h:rb r N) (i : Ix) {v} (hv:v≤N) : rb ((Function.update r (i : Ix) (v))) N := by intro j;by_cases e:j=i <;> simp [e,h,hv]
private theorem op_copy (r : Rg) (m : Mem) (i j : Ix) {N} (z:m 15=0) (hj:r j≤N) :
    Sim (.op (.add (idx i) (idx j) 15)) (embed r m) (embed ((Function.update r (i : Ix) (r j))) m) 1 N := by
  have h0 : embed r m 15=0 := (reg_out (Or.inl (by decide))).trans z
  have h := tOp (.add (idx i) (idx j) 15) (m:=embed r m) (N:=N) (by simp only [Op.words,List.mem_cons,List.not_mem_nil,or_false,reg_read,h0,Nat.add_zero];intro x h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (small _).trans (by omega) | omega)
  simpa only [exec_add,reg_read,h0,Nat.add_zero,reg_update] using h
private def mulBody := Cmd.seq (.op (.add (idx 13) (idx 13) (idx 4))) (.op (.sub (idx 12) (idx 12) (idx 11)))
private def mulLoop := Cmd.whileNZ (idx 12) mulBody
private def mulEnd (r : Rg) := (Function.update ((Function.update r (12 : Ix) (0))) (13 : Ix) (r 13 + r 12*r 4))
private theorem mul_run (r : Rg) (m : Mem) {N t} (ht:r 12=t) (h1:r 11=1) (z:m 15=0) (htN:t≤N) (ha:r 13+t*r 4≤N) :
    Sim mulLoop (embed r m) (embed (mulEnd r) m) (4*t+1) N := by
  induction t generalizing r with
  | zero =>
    have e : mulEnd r=r := by funext i;by_cases e:i=12 <;> by_cases f:i=13 <;> simp [mulEnd,Function.update_apply,e,f,ht]
    rw [e];exact tend (by decide) ((reg_read ..).trans ht)
  | succ t ih =>
    let r' := (Function.update ((Function.update r (13 : Ix) (r 13+r 4))) (12 : Ix) (t))
    have hk : r 4 ≤ N := by rw [Nat.succ_mul] at ha;(clear * - ha; omega)
    have hz : r 13 ≤ N := by (clear * - ha; omega)
    have hbody := ts (op_add r m 13 13 4 hz hk) (op_sub ((Function.update r (13 : Ix) (r 13+r 4))) m 12 12 11 (by simpa [Function.update_of_ne (by decide : (12:Ix) ≠ 13),ht] using htN) (by simp only [Fin.isValue, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, h1];(clear * - htN; omega) : _ ≤ N))
    have hh : Sim mulBody (embed r m) (embed r' m) 2 N := by simpa [mulBody,r',Function.update_of_ne,ht,h1] using hbody
    have hq : mulEnd r'=mulEnd r := by
      funext i;by_cases a : i=12 <;> by_cases b : i=13 <;> simp [mulEnd,r',Function.update_apply,a,b,ht,Nat.succ_mul] <;> (clear * - ; omega)
    have H := ih r' (by simp only [Fin.isValue, Function.update_self, r']) (by simp only [Fin.isValue, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, h1, r']) (by (clear * - htN; omega) ) (by simpa [r',Function.update_apply,Nat.succ_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ha)
    rw [hq] at H
    have h15 : embed r' m 15=0 := (reg_out (Or.inl (by decide))).trans z
    exact sc_weak (tloop (by decide) (by rw [reg_read,ht];(clear * - ; omega)) (by rw [reg_read,ht];(clear * - htN; omega)) h15 hh H) (by (clear * - ; omega) )



def A.code : A → Cmd
 | .add i j k => .op (.add (idx i) (idx j) (idx k))
 | .sub i j k => .op (.sub (idx i) (idx j) (idx k))
 | .copy i j => .op (.add (idx i) (idx j) 15)
 | .lit i x => .op (.const (idx i) x)
 | .push j => .seq (.op (.store (idx 1) (idx j))) (.op (.add (idx 1) (idx 1) (idx 11)))
 | .product j => .seq (.op (.add (idx 12) (idx j) 15)) (.seq (.op (.const (idx 13) 0)) mulLoop)

def A.out : A → Rg → Rg
 | .add i j k,r => (Function.update r (i : Ix) (r j+r k))
 | .sub i j k,r => (Function.update r (i : Ix) (r j-r k))
 | .copy i j,r => (Function.update r (i : Ix) (r j))
 | .lit i x,r => (Function.update r (i : Ix) (x))
 | .push _,r => (Function.update r (1 : Ix) (r 1+1))
 | .product j,r => (Function.update ((Function.update r (12 : Ix) (0))) (13 : Ix) (r j*r 4))

def A.words : A → Rg → List ℕ | .push j,r => [r j] | _,_ => []
def A.safe : A → Rg → ℕ → Prop
 | .add _ j k,r,N => r j≤N ∧ r k≤N
 | .sub _ j k,r,N => r j≤N ∧ r k≤N
 | .copy _ j,r,N => r j≤N
 | .lit _ x,_,N => x≤N
 | .push j,r,N => 196≤r 1 ∧ r 1+1≤N ∧ r j≤N ∧ r 11=1
 | .product j,r,N => r j≤N ∧ r j*r 4≤N ∧ r 11=1

def A.ticks : A → Rg → ℕ | .push _,_ => 2 | .product j,r => 4*r j+3 | _,_ => 1
private theorem action (a:A) (r:Rg) (m:Mem) {N} (z:m 15=0) (h:a.safe r N) :
    Sim a.code (embed r m) (embed (a.out r) (writeWords m (r 1) (a.words r))) (a.ticks r) N := by
  cases a with
  | add i j k => exact op_add r m i j k h.1 h.2
  | sub i j k => exact op_sub r m i j k h.1 h.2
  | copy i j => exact op_copy r m i j z h
  | lit i x => exact op_const r m i x h
  | push j =>
    obtain ⟨lo,hp,hj,h1⟩ := h
    have hs := op_store r m 1 j lo (by omega : r 1≤N) hj
    have ha := op_add r (Function.update m (r 1) (r j)) 1 1 11 (by omega : r 1≤N) (by omega : r 11≤N)
    simpa [A.out,A.words,A.ticks,A.code,writeWords,h1] using ts hs ha
  | product j =>
    obtain ⟨hj,hp,h1⟩ := h
    let a := (Function.update r (12 : Ix) (r j))
    let b := (Function.update a (13 : Ix) (0))
    have hh := mul_run b m (t:=r j) (by simp only [Fin.isValue, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_self, b, a]) (by simp only [Fin.isValue, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, h1, b, a]) z hj (by simpa [b,a,Function.update_apply] using hp)
    have he : mulEnd b=(Function.update ((Function.update r (12 : Ix) (0))) (13 : Ix) (r j*r 4)) := by funext i;by_cases e:i=12 <;> by_cases f:i=13 <;> simp [mulEnd,b,a,Function.update_apply,e,f]
    rw [he] at hh
    have hc := ts (op_copy r m 12 j z hj) (ts (op_const a m 13 0 (N:=N) (by (clear * - ; omega))) hh)
    rw [show 1+(1+(4*r j+1))=4*r j+3 by (clear * - ; omega)] at hc;exact hc
end TriangleMeta
namespace TriangleMeta
open TriangleRAM MinrankTW TriangleEmit

def code : List A → Cmd | [] => .skip | a::as => .seq a.code (code as)
def out : List A → Rg → Rg | [],r => r | a::as,r => out as (a.out r)
def words : List A → Rg → List ℕ | [],_ => [] | a::as,r => a.words r ++ words as (a.out r)
def ticks : List A → Rg → ℕ | [],_ => 0 | a::as,r => a.ticks r + ticks as (a.out r)
def valid : List A → Rg → ℕ → Prop | [],_,_ => True | a::as,r,N => a.safe r N ∧ a.out r 1=r 1+(a.words r).length ∧ valid as (a.out r) N
private theorem sequence (as : List A) (r:Rg) (m:Mem) {N} (z:m 15=0) (p:196≤r 1) (h:valid as r N) :
    Sim (code as) (embed r m) (embed (out as r) (writeWords m (r 1) (words as r))) (ticks as r) N := by
  induction as generalizing r m with
  | nil => exact tskip
  | cons a as ih =>
    obtain ⟨hs,hu,ht⟩ := h
    have hr := action a r m z hs
    have nh : writeWords m (r 1) (a.words r) 15=0 := (writeWords_frame (Or.inl (by (clear * - p hu; omega)))).trans z
    have hl := ih (a.out r) _ nh (by (clear * - p hu; omega)) ht
    simp only [words,writeWords_append,← hu];exact ts hr hl

def layer (last : Bool) : List A := [if last then .lit 15 17 else .copy 15 8,
    .push 5, .push 6, .push 7, .push 2, .push 3, .push 4, .push 15,
    .copy 2 15, .add 3 3 6, .product 7, .copy 4 13,
    .add 5 5 9, .add 8 8 9, .sub 10 10 11]
def trailer : List A := [.push 4,.product 3,.add 13 13 11,.push 13]

def record (r : Rg) (last : Bool) := [r 5,r 6,r 7,r 2,r 3,r 4,if last then 17 else r 8]
def trailerData (r : Rg) := [r 4,1+r 3*r 4]

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
private theorem layer_words (last : Bool) (r : Rg) : words (layer last) r=record r last := by cases last <;> rfl
private theorem trailer_words (r : Rg) (h : r 11=1) : words trailer r=trailerData r := by change [r 4, r 3*r 4+r 11] = [r 4,1+r 3*r 4]; rw [h,Nat.add_comm]
private theorem layer_ticks (last : Bool) (r : Rg) : ticks (layer last) r=24+4*r 7 := by cases last <;> change 1+(2+(2+(2+(2+(2+(2+(2+(1+(1+((4*r 7+3)+(1+(1+(1+(1+0)))))))))))))) = _ <;> omega
private theorem trailer_ticks (r : Rg) : ticks trailer r=8+4*r 3 := by change 2+((4*r 3+3)+(1+(2+0))) = _; omega

def layerSafe (r : Rg) (N : ℕ) := rb r N ∧ 196 ≤ r 1 ∧ r 1+7≤N ∧ r 7*r 4≤N ∧ r 11=1
private theorem layer_valid (last : Bool) (r : Rg) {N} (h : layerSafe r N) : valid (layer last) r N := by
  obtain ⟨hr,hp,hl,hm,h1⟩ := h
  have h3 := hr 3;have h2:=hr 2;have h4:=hr 4;have h5:=hr 5;have h6:=hr 6;have h7:=hr 7;have h8:=hr 8;have h9:=hr 9;have h10:=hr 10
  cases last <;> simp (config := { decide := true }) only [layer, ↓reduceIte, Fin.isValue, valid, A.safe, A.out, ne_eq,
    Function.update_of_ne, A.words, List.length_nil, add_zero, Order.add_one_le_iff, Function.update_self,
    List.length_cons, zero_add, Nat.add_left_cancel_iff, Nat.reduceLeDiff, Function.update_idem, and_self, and_true,
    true_and] <;> omega

def trailerSafe (r : Rg) (N : ℕ) := rb r N ∧ 196≤r 1 ∧ r 1+2≤N ∧ 1+r 3*r 4≤N ∧ r 11=1
private theorem trailer_valid (r : Rg) {N} (h : trailerSafe r N) : valid trailer r N := by
  obtain ⟨hr,hp,hl,hm,h1⟩ := h;have hprod : r 3*r 4 ≤ N := by omega
  have ha : r 3*r 4+r 11 ≤ N := by omega
  exact ⟨⟨hp,by omega,hr 4,h1⟩,rfl,⟨hr 3,hprod,h1⟩,rfl,
    ⟨hprod,hr 11⟩,rfl,⟨by change 196 ≤ r 1+1;omega,hl,ha,h1⟩,rfl,trivial⟩

theorem run_layer (last : Bool) (r:Rg) (m:Mem) {N} (h:layerSafe r N) (z:m 15=0) :
    Sim (code (layer last)) (embed r m) (embed (out (layer last) r) (writeWords m (r 1) (record r last))) (24+4*r 7) N := by
  simpa only [layer_words,layer_ticks] using sequence (layer last) r m z h.2.1 (layer_valid _ _ h)

theorem run_trailer (r:Rg) (m:Mem) {N} (h:trailerSafe r N) (z:m 15=0) :
    Sim (code trailer) (embed r m) (embed (out trailer r) (writeWords m (r 1) (trailerData r))) (8+4*r 3) N := by
  simpa only [trailer_words,trailer_ticks,trailer_words r h.2.2.2.2] using sequence trailer r m z h.2.1 (trailer_valid r h)

end TriangleMeta
namespace TriangleMeta
open TriangleRAM TriangleEmit MinrankTW
private theorem tbranch0 {i a b m w k N} (hi:i≤200) (hz:m i=0) (h:Sim a m w k N) : Sim (.branch i a b) m w (1+k) N := by
  intro pc;apply (branch_zero hz (h _)).weaken
  have J := tj (m:=m) (N:=N) hi (show pc+1+b.size+1 ≤ pc+(Cmd.branch i a b).size by simp only [Cmd.size, Order.add_one_le_iff];(clear * - ; omega)) (by (clear * - hz; omega))
  have H := monoS (N:=N) (show pc+1+b.size+1+a.size ≤ pc+(Cmd.branch i a b).size by simp only [Cmd.size];(clear * - ; omega))
  have HH := Nat.mul_le_mul_left k H; rw [Nat.add_mul,one_mul];(clear * - J HH; omega)
private theorem tbranch1 {i a b m w k N} (hi:i≤200) (hn:m i≠0) (hm:m i≤N) (hz:w 15=0) (h:Sim b m w k N) : Sim (.branch i a b) m w (2+k) N := by
  intro pc;apply (branch_nonzero hn hz (h _)).weaken
  have J := tj (m:=m) (N:=N) hi (show pc+1+b.size+1 ≤ pc+(Cmd.branch i a b).size by simp only [Cmd.size, Order.add_one_le_iff];(clear * - ; omega)) hm
  have J' := tj (m:=w) (N:=N) (i:=15) (by decide) (Nat.le_refl (pc+(Cmd.branch i a b).size)) (by (clear * - hz; omega))
  have H := monoS (N:=N) (show pc+1+b.size ≤ pc+(Cmd.branch i a b).size by simp only [Cmd.size];(clear * - ; omega))
  have HH := Nat.mul_le_mul_left k H;rw [Nat.add_mul];(clear * - J J' HH; omega)

def dec (r : Rg) := Function.update r (0:Ix) (r 0-1)
def ending (r:Rg) := decide (r 0≤1)
def next (r : Rg) := out (layer (ending r)) (dec r)
def packet (r : Rg) := record (dec r) (ending r)
def one : Cmd := .seq (.op (.sub (idx 0) (idx 0) (idx 11))) (.branch (idx 0) (code (layer true)) (code (layer false)))
def phase : Cmd := .whileNZ (idx 10) one

def lastPtr (r : Rg) := if r 0≤1 then 17 else r 8
private theorem packet_eq (r:Rg) : packet r=[r 5,r 6,r 7,r 2,r 3,r 4,lastPtr r] := by simp only [packet, record, dec, Fin.isValue, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, ending, decide_eq_true_eq, lastPtr]

private theorem iter_run (r:Rg) (m:Mem) {N} (h:layerSafe r N) (z:m 15=0) :
    Sim one (embed r m) (embed (next r) (writeWords m (r 1) (packet r))) (27+4*r 7) N := by
  have hs := op_sub r m 0 0 11 (h.1 0) (h.1 11)
  have hs' : Sim (.op (.sub (idx 0) (idx 0) (idx 11))) (embed r m) (embed (dec r) m) 1 N := by simpa only [dec,h.2.2.2.2] using hs
  have hd : layerSafe (dec r) N := by
    have hr : rb (dec r) N := upd_rb h.1 _ (Nat.le_trans (Nat.sub_le ..) (h.1 0)); exact ⟨hr,by simpa [dec] using h.2⟩
  have H := run_layer (ending r) (dec r) m hd z
  have hcnt : embed (dec r) m (idx 0) = r 0-1 := by simp [dec]
  have hN : embed (dec r) m (idx 0) ≤ N := by rw [hcnt]; exact (Nat.sub_le ..).trans (h.1 0)
  have h15 : embed (next r) (writeWords m (r 1) (packet r)) 15=0 := (reg_out (Or.inl (by decide))).trans ((writeWords_frame (Or.inl (by have := h.2.1;(clear * - this; omega)))).trans z)
  change Sim (code (layer (ending r))) (embed (dec r) m) (embed (next r) (writeWords m ((dec r) 1) (packet r))) _ N at H
  simp only [show dec r 1=r 1 by simp only [dec, Fin.isValue, ne_eq, one_ne_zero, not_false_eq_true, Function.update_of_ne], show dec r 7=r 7 by simp only [dec, Fin.isValue, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne]] at H
  by_cases hl : r 0≤1
  · rw [show ending r=true by simp only [ending, Fin.isValue, hl, decide_true]] at H
    exact sc_weak (ts hs' (tbranch0 (b:=code (layer false)) (by decide) (by (clear * - hcnt hl; omega)) H)) (by (clear * - ; omega))
  · rw [show ending r=false by simp only [ending, Fin.isValue, hl, decide_false]] at H
    exact sc_weak (ts hs' (tbranch1 (a:=code (layer true)) (by decide) (by (clear * - hcnt hl; omega)) hN h15 H)) (by (clear * - ; omega))

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
private theorem next_fields (r:Rg) (h1:r 11=1) :
    next r 0=r 0-1 ∧ next r 1=r 1+7 ∧ next r 2=lastPtr r ∧ next r 3=r 3+r 6 ∧
    next r 4=r 7*r 4 ∧ next r 5=r 5+r 9 ∧ next r 6=r 6 ∧ next r 7=r 7 ∧ next r 8=r 8+r 9 ∧ next r 9=r 9 ∧ next r 10=r 10-1 ∧ next r 11=1 := by
  by_cases hl:r 0≤1
  · simp (config := { decide := true }) only [next, layer, ending, Fin.isValue, hl, decide_true, ↓reduceIte, dec,
    Nat.sub_eq_zero_of_le, out, A.out, ne_eq, Function.update_of_ne, Function.update_self, Function.update_idem, h1,
    Nat.add_right_cancel_iff, Nat.add_left_cancel_iff, lastPtr, and_self]
  · simp (config := { decide := true }) only [next, layer, ending, Fin.isValue, hl, decide_false,
    Bool.false_eq_true, ↓reduceIte, dec, out, A.out, ne_eq, Function.update_of_ne, Function.update_self,
    Function.update_idem, h1, Nat.add_right_cancel_iff, Nat.add_left_cancel_iff, lastPtr, and_self]
private theorem next_rb (r:Rg) {N} (h:layerSafe r N) (hx:r 3+r 6≤N) (hy:r 5+r 9≤N) (hz:r 8+r 9≤N) : rb (next r) N := by
  obtain ⟨hr,hp,h7,hm,h1⟩ := h
  have hz0 := hr 0; have hz10 := hr 10; have hz7 := hr 7; have hz8 := hr 8
  obtain ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11⟩ := next_fields r h1
  have extra : next r 12=0 ∧ next r 13=r 7*r 4 ∧ next r 14=r 14 ∧ next r 15=lastPtr r := by
    by_cases hl:r 0≤1
    · simp (config := { decide := true }) only [next, layer, ending, Fin.isValue, hl, decide_true, ↓reduceIte, dec,
    Nat.sub_eq_zero_of_le, out, A.out, ne_eq, Function.update_of_ne, Function.update_self, Function.update_idem, h1,
    lastPtr, and_self]
    · simp (config := { decide := true }) only [next, layer, ending, Fin.isValue, hl, decide_false,
    Bool.false_eq_true, ↓reduceIte, dec, out, A.out, ne_eq, Function.update_of_ne, Function.update_self,
    Function.update_idem, h1, lastPtr, and_self]
  obtain ⟨f12,f13,f14,f15⟩ := extra
  have hlp : lastPtr r ≤ N := by unfold lastPtr;split <;> omega
  intro i;fin_cases i
  · change next r 0 ≤ N; rw [f0]; (clear * - hz0; omega)
  · change next r 1 ≤ N; rw [f1]; exact h7
  · change next r 2 ≤ N; rw [f2]; exact hlp
  · change next r 3 ≤ N; rw [f3]; exact hx
  · change next r 4 ≤ N; rw [f4]; exact hm
  · change next r 5 ≤ N; rw [f5]; exact hy
  · change next r 6 ≤ N; rw [f6]; exact hr 6
  · change next r 7 ≤ N; rw [f7]; exact hr 7
  · change next r 8 ≤ N; rw [f8]; exact hz
  · change next r 9 ≤ N; rw [f9]; exact hr 9
  · change next r 10 ≤ N; rw [f10]; (clear * - hz0 hz10; omega)
  · change next r 11 ≤ N; rw [f11]; (clear * - hp h7 f1; omega)
  · change next r 12 ≤ N; rw [f12]; (clear * - ; omega)
  · change next r 13 ≤ N; rw [f13]; exact hm
  · change next r 14 ≤ N; rw [f14]; exact hr 14
  · change next r 15 ≤ N; rw [f15]; exact hlp

def endPhase : ℕ → Rg → Rg | 0,r=>r | k+1,r=>endPhase k (next r)
def packets : ℕ → Rg → List ℕ | 0,_=>[] | k+1,r=>packet r ++ packets k (next r)

def ready (k:ℕ) (r:Rg) (N:ℕ) := rb r N ∧ 196≤r 1 ∧ r 1+7*k≤N ∧ r 3+k*r 6≤N ∧ r 5+k*r 9≤N ∧ r 8+k*r 9≤N ∧ r 4*r 7^k≤N ∧ 0<r 7 ∧ r 11=1 ∧ r 10=k

theorem run_phase (k:ℕ) (r:Rg) (m:Mem) {N} (H:ready k r N) (z:m 15=0) :
    Sim phase (embed r m) (embed (endPhase k r) (writeWords m (r 1) (packets k r))) (k*(29+4*r 7)+1) N := by
  induction k generalizing r m with
  | zero =>
    have t : r 10=0 := H.2.2.2.2.2.2.2.2.2
    simpa only [Nat.zero_mul,Nat.zero_add,endPhase,packets,writeWords,phase] using (tend (b:=one) (N:=N) (by decide : idx 10 ≤ 200) ((reg_read r m 10).trans t))
  | succ k ih =>
    obtain ⟨hr,hp,hptr,hw,hl,hd,hc,hpos,h1,hk⟩ := H
    rw [Nat.succ_mul] at hw hl hd
    have hx : (r 7*r 4)*r 7^k = r 4*r 7^(k+1) := by rw [pow_succ]; ring
    have hprod : (r 7*r 4)*r 7^k ≤ N := hx ▸ hc
    have hcurr := (Nat.le_mul_of_pos_right (r 7*r 4) (pow_pos hpos k)).trans hprod
    have hs : layerSafe r N := ⟨hr,hp,by (clear * - hptr hk; omega),hcurr,h1⟩
    obtain ⟨_h0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11⟩ := next_fields r h1
    have Hnew : ready k (next r) N := by
      unfold ready;rw [e1,e3,e4,e5,e6,e7,e8,e9,e10,e11];refine ⟨next_rb _ hs (by (clear * - hw e3; omega) ) (by (clear * - hl e5; omega) ) (by (clear * - hd e8; omega) ),by omega,by omega,by omega,by omega,by omega,?_,hpos,rfl,by omega⟩
      exact hprod
    let m' := writeWords m (r 1) (packet r)
    have hz' : m' 15=0 := (writeWords_frame (Or.inl (by (clear * - hp e1; omega) ))).trans z
    have step := iter_run r m hs z
    have rest := ih (next r) m' Hnew hz'
    have pl : (packet r).length=7 := by rw [packet_eq];rfl
    have full := tloop (by decide : idx 10≤200) (by rw [reg_read,hk];(clear * - hk; omega)) (by rw [reg_read];exact hr 10) ((reg_out (Or.inl (by decide))).trans hz') step rest
    simp only [packets,writeWords_append,pl,←e1,endPhase];apply sc_weak full;rw [e7,Nat.succ_mul k (29+4*r 7)];(clear * - ; omega)
end TriangleMeta
namespace TriangleMeta
open TriangleRAM TriangleEmit MinrankTW

def descriptors (s i prev w c : ℕ) : List (ℕ × ℕ) → List ℕ
  | [] => [c,1+w*c]
  | (u,v)::xs =>
    let d:=if xs.isEmpty then 17 else (2*i+3)*s
    [(2*i+2)*s,u,v,prev,w,c,d] ++ descriptors s (i+1) d (u+w) (v*c) xs
private theorem last_eq (k : ℕ) (xs : List (ℕ×ℕ)) (r : Rg) {i s} (hg:r 0=k+1+xs.length) (hd:r 8=(2*i+3)*s) :
    lastPtr r=if (List.replicate k (r 6,r 7) ++ xs).isEmpty then 17 else (2*i+3)*s := by
  cases k <;> cases xs <;> simp [lastPtr,hg,hd] <;> omega



theorem packets_spec (k : ℕ) (tail : List (ℕ×ℕ)) (r : Rg) (s i : ℕ) (hg : r 0=k+tail.length)
    (ha:r 5=(2*i+2)*s) (hd:r 8=(2*i+3)*s) (hx:r 9=2*s) (ho:r 11=1) :
    packets k r ++ descriptors s (i+k) (endPhase k r 2) (endPhase k r 3) (endPhase k r 4) tail =
    descriptors s i (r 2) (r 3) (r 4) (List.replicate k (r 6,r 7) ++ tail) := by
  induction k generalizing r i with
  | zero => simp only [packets, add_zero, endPhase, Fin.isValue, List.nil_append, List.replicate_zero]
  | succ k ih =>
    obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11⟩:=next_fields r ho
    obtain hnext := ih (next r) (i+1) (by rw [e0,hg];(clear * - hg; omega)) (by rw [e5,ha,hx];ring) (by rw [e8,hd,hx];ring) (by rw [e9,hx]) e11
    rw [e6,e7,e2,e3,e4] at hnext
    have hl := last_eq k tail r hg hd
    rw [packets,endPhase,List.append_assoc,show i+(k+1)=i+1+k by (clear * - ; omega),hnext,packet_eq,ha,hl]; simp only [List.replicate_succ,List.cons_append,descriptors,Nat.add_comm (r 6) (r 3)]

theorem end_fields (k : ℕ) (r : Rg) (h1:r 11=1) :
    endPhase k r 0=r 0-k ∧ endPhase k r 1=r 1+7*k ∧ endPhase k r 3=r 3+k*r 6 ∧
    endPhase k r 4=r 4*r 7^k ∧ endPhase k r 5=r 5+k*r 9 ∧ endPhase k r 6=r 6 ∧ endPhase k r 7=r 7 ∧
    endPhase k r 8=r 8+k*r 9 ∧ endPhase k r 9=r 9 ∧ endPhase k r 10=r 10-k ∧ endPhase k r 11=1 := by
  induction k generalizing r with
  | zero => simp only [endPhase, Fin.isValue, tsub_zero, mul_zero, add_zero, zero_mul, pow_zero, mul_one, h1, and_self]
  | succ k ih =>
    obtain ⟨a,b,c,d,e,f,g,h,i,j,l,m⟩ := next_fields r h1
    obtain ⟨a',b',d',e',f',g',h',i',j',l',m'⟩ := ih (next r) m
    simp only [endPhase,a',b',d',e',f',g',h',i',j',l',m',a,b,d,e,f,g,h,i,j,l,m,pow_succ,Nat.succ_mul]
    repeat' constructor
    all_goals first | (clear * - ; omega) | ring
end TriangleMeta
namespace TriangleMeta
open TriangleRAM TriangleEmit MinrankTW

def switchCode : Cmd := .seq (.op (.add (idx 6) 196 15)) (.seq (.op (.add (idx 7) 197 15)) (.op (.add (idx 10) (idx 0) 15)))
def switchR (r : Rg) (u v : ℕ) := (Function.update ((Function.update ((Function.update r (6 : Ix) (u))) (7 : Ix) (v))) (10 : Ix) (r 0))
private theorem external_copy {N a : ℕ} (i:Ix) (r:Rg) (m:Mem) (z:m 15=0) (hb:196≤a) (hl:a≤300) (hv:m a≤N) :
   Sim (.op (.add (idx i) a 15)) (embed r m) (embed ((Function.update r (i : Ix) (m a))) m) 1 N := by
  have h0 : embed r m 15=0 := (reg_out (Or.inl (by decide))).trans z
  have ha : embed r m a=m a := reg_out (Or.inr hb)
  have step := tOp (.add (idx i) a 15) (m:=embed r m) (N:=N) (by simp only [Op.words,List.mem_cons,List.not_mem_nil,or_false,ha,h0,Nat.add_zero];intro x h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (small _).trans (by (clear * - ; omega)) | omega)
  simpa only [exec_add,ha,h0,Nat.add_zero,reg_update] using step
private theorem switch_run (r:Rg) (m:Mem) {N} (z:m 15=0) (h:r 0 ≤ N) (hu:m 196 ≤ N) (hv:m 197 ≤ N) :
   Sim switchCode (embed r m) (embed (switchR r (m 196) (m 197)) m) 3 N := by
  have a := external_copy 6 r m z (by decide : 196≤196) (by decide) hu
  have b := external_copy 7 ((Function.update r (6 : Ix) (m 196))) m z (by decide : 196≤197) (by decide) hv
  have c := op_copy ((Function.update ((Function.update r (6 : Ix) (m 196))) (7 : Ix) (m 197))) m 10 0 z (by simpa using h)
  simpa only [switchCode,switchR,show ((Function.update ((Function.update r (6 : Ix) (m 196))) (7 : Ix) (m 197))) 0=r 0 by simp only [Fin.isValue, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne]] using ts a (ts b c)

def writer := Cmd.seq phase (.seq switchCode (.seq phase (code trailer)))
def finishRegs (r : Rg) (t q u v : ℕ) := endPhase q (switchR (endPhase t r) u v)
def descriptorTicks (t q u v w : ℕ) := t*(29+4*u)+1 + (3+(q*(29+4*v)+1+(8+4*w)))



theorem writer_run (r:Rg) (m:Mem) (s t q N : ℕ)
   (hs:r 1=s) (hbig : 198 ≤ s) (z:m 15=0) (h0:r 0=t+q) (hp:r 2=17) (hw:r 3=0) (hc:r 4=1)
   (ha:r 5=2*s) (hd:r 8=3*s) (hx:r 9=2*s)
   (H0:ready t r N) (H1:ready q (switchR (endPhase t r) (m 196) (m 197)) N)
   (Ht:trailerSafe (finishRegs r t q (m 196) (m 197)) N) :
   let f:=finishRegs r t q (m 196) (m 197)
   let shape:=List.replicate t (r 6,r 7) ++ List.replicate q (m 196,m 197)
   Sim writer (embed r m) (embed (out trailer f) (writeWords m s (descriptors s 0 17 0 1 shape)))
     (descriptorTicks t q (r 7) (m 197) (f 3)) N := by
  dsimp only
  let a := endPhase t r
  let b := switchR a (m 196) (m 197)
  let f := endPhase q b
  let w1 := packets t r
  let w2 := packets q b
  let m1 := writeWords m s w1
  let m2 := writeWords m1 (b 1) w2
  have h1 := H0.2.2.2.2.2.2.2.2.1
  obtain ⟨a0,a1,a3,a4,a5,a6,a7,a8,a9,a10,a11⟩:=end_fields t r h1
  change a 0=_ at a0;change a 1=_ at a1;change a 5=_ at a5;change a 8=_ at a8;change a 9=_ at a9
  have hz1 (i:ℕ) (hi:i<198) : m1 i=m i := writeWords_frame (Or.inl (by (clear * - hs hbig a1 hi; omega) ))
  have hz2 : m2 15=0 := by
    have hb : b 1=a 1 := by simp only [switchR, Fin.isValue, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, b]
    have he : 15<b 1 := by (clear * - hs hbig a1 hb; omega)
    exact (writeWords_frame (Or.inl he)).trans ((hz1 15 (by decide)).trans z)
  have pp1 := run_phase t r m H0 z; rw [hs] at pp1
  have rb1 : rb b N := H1.1
  have b0 : b 0=q := by simp only [switchR, Fin.isValue, a0, h0, add_tsub_cancel_left, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, b]
  have ub := rb1 6; have vb := rb1 7;have a0b := rb1 0
  simp only [switchR, Fin.isValue, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_self, b] at ub vb a0b
  have sw := switch_run a m1 ((hz1 15 (by decide)).trans z) a0b (by rwa [hz1 196 (by decide)]) (by rwa [hz1 197 (by decide)])
  rw [hz1 196 (by decide),hz1 197 (by decide)] at sw
  have pp2 := run_phase q b m1 H1 ((hz1 15 (by decide)).trans z)
  have tr := run_trailer f m2 Ht hz2
  have combined := ts pp1 (ts sw (ts pp2 tr))
  have s1 := packets_spec t (List.replicate q (m 196,m 197)) r s 0 (by simpa using h0) (by simpa using ha) (by simpa using hd) hx h1
  have hba : b 5=(2*t+2)*s := by simp only [switchR, Fin.isValue, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, a5, ha, hx, b];ring
  have hbd : b 8=(2*t+3)*s := by simp only [switchR, Fin.isValue, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, a8, hd, hx, b];ring
  have hbx : b 9=2*s := by simp only [switchR, Fin.isValue, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, a9, hx, b]
  have bh := H1.2.2.2.2.2.2.2.2.1
  have s2 := packets_spec q [] b s t (by simpa using b0) hba hbd hbx bh
  have tail : w2 ++ trailerData f = descriptors s t (a 2) (a 3) (a 4) (List.replicate q (m 196,m 197)) := by
    simpa [w2,trailerData,f,descriptors,b,switchR] using s2
  have outEq : w1 ++ (w2 ++ trailerData f) = descriptors s 0 17 0 1 (List.replicate t (r 6,r 7) ++ List.replicate q (m 196,m 197)) := by
    rw [tail]; simpa [w1,hp,hw,hc,a] using s1
  have pl (v:Rg) (k:ℕ) : (packets k v).length=7*k := by
    induction k generalizing v with
    | zero => rfl
    | succ k ih => simp only [packets,List.length_append,packet_eq,List.length_cons,List.length_nil,ih];(clear * - ; omega)
  have p1 : b 1=s+w1.length := by simp only [switchR, Fin.isValue, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, a1, hs, pl, Nat.add_left_cancel_iff, b, w1]
  have p2 : f 1=b 1+w2.length := by simpa [f,w2,pl] using (end_fields q b bh).2.1
  have q7 : b 7=m 197 := by simp only [switchR, Fin.isValue, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_self, b]
  change Sim writer _ (embed _ (writeWords m s _)) _ N
  rw [←outEq,writeWords_append,writeWords_append,←p1,←p2]
  simpa only [writer,descriptorTicks,q7,m2,m1,finishRegs,f,b,a] using combined
end TriangleMeta
namespace TriangleMeta
open TriangleRAM TriangleEmit MinrankTW


def regs (m:Mem) : Rg := fun i=>m (idx i)
private theorem embed_regs (m:Mem) : embed (regs m) m=m := by
  funext i;unfold embed;split
  · rename_i hi;simp only [regs, idx, show 180 + (i - 180) = i by omega]
  · rfl

def readParams : List (Ix × ℕ) := [(0,199),(1,198),(6,200),(7,201),(10,202)]
def readCode : List (Ix × ℕ) → Cmd | [] => .skip | (i,a)::ps=> .seq (.op (.add (idx i) a 15)) (readCode ps)
def readRegs : List (Ix × ℕ) → Rg → Mem → Rg | [],r,_=>r | (i,a)::ps,r,m=>readRegs ps ((Function.update r (i : Ix) (m a))) m
private theorem read_run (ps : List (Ix×ℕ)) (r:Rg) (m:Mem) {N} (z:m 15=0) (h : ∀ x∈ps, 196≤x.2 ∧ x.2≤300 ∧ m x.2≤N) :
   Sim (readCode ps) (embed r m) (embed (readRegs ps r m) m) ps.length N := by
  induction ps generalizing r with
  | nil => exact tskip
  | cons x ps ih =>
    obtain ⟨l,u,v⟩:=h x List.mem_cons_self
    have t:=ih ((Function.update r (x.1 : Ix) (m x.2))) (fun a ha=>h a (List.mem_cons_of_mem _ ha))
    simpa only [readCode,readRegs,List.length_cons,Nat.add_comm 1] using ts (external_copy x.1 r m z l u v) t

def initOps : List A := [.lit 2 17,.lit 3 0,.lit 4 1,.add 5 1 1,.add 9 1 1,.add 8 5 1,.lit 11 1]
def loaded (m:Mem) := out initOps (readRegs readParams (regs m) m)
def prologue := Cmd.seq (readCode readParams) (code initOps)
private theorem init_run (m:Mem) {N} (z:m 15=0) (hg:good m N) (hp : 203 ≤ m 198) (hh : 3*m 198 ≤ N) :
    Sim prologue m (embed (loaded m) m) 12 N := by
  let r:=readRegs readParams (regs m) m
  have a:=read_run readParams (regs m) m z (N:=N) (fun x hx=>by simp only [readParams,List.mem_cons,List.not_mem_nil,or_false] at hx;rcases hx with rfl|rfl|rfl|rfl|rfl <;> exact ⟨by decide,by decide,hg _⟩)
  rw [embed_regs] at a
  have rp : r 1=m 198 := by rfl
  have h : valid initOps r N := by simp (config:={decide:=true}) [initOps,valid,A.out,A.words,A.safe,Function.update_apply,rp];omega
  have b :=sequence initOps r m z (by omega) h
  simpa only [initOps,loaded,r,words,A.words,List.nil_append,writeWords,ticks,A.ticks,readParams,List.length_cons,List.length_nil,prologue] using ts a b

private theorem scalarOp {m:Mem} {N} (i j : ℕ) (hi:i≤300) (hj:j≤300) (z:m 15=0) (v:m j≤N) :
    Sim (.op (.add i j 15)) m (Function.update m i (m j)) 1 N := by
  have a:=tOp (.add i j 15) (m:=m) (N:=N) (by simp only [Op.words,List.mem_cons,List.not_mem_nil,or_false,z,Nat.add_zero];intro k h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> omega)
  simpa [z] using a

def handoff := Cmd.seq (.op (.add 0 198 15)) (.op (.add 1 199 15))
def call := Cmd.seq prologue (.seq writer handoff)



theorem run_call (m:Mem) (s t q N:ℕ) (hs:m 198=s) (hcount:m 199=t+q) (ht:m 202=t)
    (hp : 203 ≤ s) (hN : 3*s ≤ N) (hg:good m N) (z:m 15=0)
    (H0:ready t (loaded m) N)
    (H1:ready q (switchR (endPhase t (loaded m)) (m 196) (m 197)) N)
    (Ht:trailerSafe (finishRegs (loaded m) t q (m 196) (m 197)) N) :
    let r:=loaded m
    let f:=finishRegs r t q (m 196) (m 197)
    let shape:=List.replicate t (m 200,m 201)++List.replicate q (m 196,m 197)
    let data:=descriptors s 0 17 0 1 shape
    ∃ w:Mem, Sim call m w (14+descriptorTicks t q (m 201) (m 197) (f 3)) N ∧
      w 0=s ∧ w 1=t+q ∧ Span w s data ∧ ((∀ x ∈ data, x≤N) → good w N) ∧
      ∀ i, i≠0 → i≠1 → (i < 180 ∨ 196 ≤ i) → (i < s ∨ s+data.length ≤ i) → w i=m i := by
  dsimp only
  let r:=loaded m;let f:=finishRegs r t q (m 196) (m 197)
  let data:=descriptors s 0 17 0 1 (List.replicate t (m 200,m 201)++List.replicate q (m 196,m 197))
  let base:=writeWords m s data;let a:=embed (out trailer f) base
  have r1 : r 1=s := by change m 198=s; exact hs
  have r0 : r 0=t+q := by change m 199=t+q; exact hcount
  have r5 : r 5=2*s := by change m 198+m 198=2*s;(clear * - hs; omega)
  have r8 : r 8=3*s := by change m 198+m 198+m 198=3*s;(clear * - hs; omega)
  have a1:=init_run m z hg (by (clear * - hs hp r1; omega) ) (by (clear * - hs hN r1; omega) )
  have a2:=writer_run r m s t q N r1 (by (clear * - hp r1; omega) ) z r0 rfl rfl rfl r5 r8 r5 H0 H1 Ht
  have outside (i:ℕ) (hi : i < 180 ∨ 196 ≤ i) (hh : i < s ∨ s+data.length ≤ i) : a i=m i:= (reg_out hi).trans (writeWords_frame hh)
  have za : a 15=0 := (outside 15 (Or.inl (by decide)) (Or.inl (by (clear * - hp r1; omega) ))).trans z
  have x198 : a 198=s := (outside 198 (Or.inr (by decide)) (Or.inl (by (clear * - hp r1; omega) ))).trans hs
  have x199 : a 199=t+q := (outside 199 (Or.inr (by decide)) (Or.inl (by (clear * - hp r1 x198; omega) ))).trans hcount
  have sa:=scalarOp 0 198 (by decide) (by decide) za (by rw [x198];(clear * - hp hN r1 x198; omega) : a 198≤N)
  let b:=Function.update a 0 (a 198)
  have zb : b 15=0 := by simpa [b] using za
  have bx : b 199=t+q := by simpa [b] using x199
  have u:=hg 199
  have sb:=scalarOp 1 199 (by decide) (by decide) zb (by rw [bx];(clear * - hcount ht r0 x199 bx u; omega) : b 199≤N)
  let w:=Function.update b 1 (b 199)
  have both : Sim handoff a w 2 N := ts sa sb
  have full := ts a1 (ts a2 both)
  have wr (i:ℕ) (h0:i≠0) (h1:i≠1) : w i=a i := by simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, Function.update_of_ne, Function.update_of_ne h1, Function.update_of_ne h0, w, b]
  refine ⟨w,?_,by simp only [x198, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, Function.update_of_ne, zero_ne_one, Function.update_self, w, b],by simp only [bx, Function.update_self, Nat.add_left_cancel_iff, w],?_,?_,fun i h0 h1 hi hh=>(wr i h0 h1).trans (outside i hi hh)⟩
  · change Sim call _ _ (14+descriptorTicks t q (m 201) (m 197) (f 3)) _
    have rr : r 7=m 201 := rfl
    simpa only [call,rr,show ∀ n:ℕ,12+(n+2)=14+n by (clear * - ; omega)] using full
  · apply span_ext (writeWords_span m s data);intro i hi _;have ha := wr i (by (clear * - hp r1 x198 hi; omega) ) (by (clear * - hp r1 x198 hi; omega) )
    rw [ha];exact (reg_out (r:=out trailer f) (m:=base) (Or.inr (by (clear * - hp r1 x198 hi; omega) ))).symm
  · intro hd i
    have baseBound : good base N := writeWords_bound hg hd
    have fr := Ht.1
    have bb : rb (out trailer f) N := by
      intro j
      have p := Ht.2.2.1; have c := Ht.2.2.2.1; have en := Ht.2.2.2.2
      change _ ≤ N at p c; change f 11=1 at en
      change f 1+2≤N at p; change 1+f 3*f 4≤N at c
      by_cases a:j=1 <;> by_cases b:j=12 <;> by_cases d:j=13 <;> simp [trailer,out,A.out,Function.update_apply,a,b,d,en] <;> first | exact fr _ | omega
    have bound : good a N := by intro j;unfold a embed;split <;> first | exact bb _ | exact baseBound _
    by_cases e:i=0
    · subst i;simp only [x198, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, Function.update_of_ne, zero_ne_one, Function.update_self, ge_iff_le, w, b];(clear * - hp hN r1 x198; omega)
    by_cases e1:i=1
    · subst i;simp only [bx, Function.update_self, ge_iff_le, w];(clear * - hcount ht r0 x199 bx u; omega)
    exact (wr i e e1) ▸ bound i
end TriangleMeta
namespace TriangleEmit
open TriangleRAM MinrankTW


theorem flex_layout (bs : List Blob) (s : ℕ) (hs : stride bs ≤ s) (hb : ∀ b ∈ bs, Uniform b.width b.rows ∧ 0 < b.rows.length) :
    layout ((2*bs.length+4)*s) s 17 0 [[]] (allocate s 0 bs) := by
  apply layout_aux bs s bs.length 0 0 17 [[]]
  · simp
  · simp
  · simp
  · simp only [zero_add, List.length_cons, List.length_nil, one_mul];unfold stride at hs; linarith only [hs,Nat.zero_le bs.length,Nat.zero_le (blobsWidth bs),Nat.zero_le (cardinality bs)]
  · unfold stride at hs;omega
  · intro x hx;simpa using hx
  · decide
  · exact hb

private theorem metaStream_eq (s i p w c : ℕ) (shape : List (ℕ×ℕ)) : TriangleMeta.descriptors s i p w c shape=descriptorWords s i p w c shape := by
  induction shape generalizing i p w c with
  | nil => rfl
  | cons x xs ih => rcases x with ⟨a,b⟩;simp only [TriangleMeta.descriptors, List.isEmpty_iff, ih, List.cons_append, List.nil_append, descriptorWords]

theorem emit_from_flexible_metadata (bs : List Blob) (m : Mem) {s N : ℕ} (hlow : stride bs ≤ s) (hlim : (2*bs.length+4)*s ≤ N)
    (hb : ∀ b ∈ bs, Uniform b.width b.rows ∧ 0 < b.rows.length) (hg : Good m N)
    (hp : m 0=s) (hc : m 1=bs.length)
    (hs : Span m s (TriangleMeta.descriptors s 0 17 0 1 (sizes bs)))
    (ht : ∀ L ∈ allocate s 0 bs, Span m L.atAddr L.table.flatten) :
    ∃ final : Mem, Sim preparedWriter m final (2+(bs.length+1)*(40+7*blobsWidth bs)*(cardinality bs+1)) N ∧
    ∀ pc, FasterExactColoring.ThreeColor.output ⟨pc,final⟩=cardinality bs :: (result [[]] (allocate s 0 bs)).flatten := by
  let ls := allocate s 0 bs
  have hl : ls.length=bs.length := allocate_count ..
  have hw : (ls.map Layer.width).sum=blobsWidth bs := allocate_width ..
  have hcount : (result [[]] ls).length=cardinality bs := by simp only [allocated_rows, List.length_cons, List.length_nil, zero_add, one_mul, ls]
  have hS : 40+8*bs.length ≤ s := by unfold stride at hlow;(clear * - hlow hp hc hl; omega)
  have hN : 2*s≤N := (Nat.mul_le_mul_right s (by (clear * - hc hl; omega)  : 2≤2*bs.length+4)).trans hlim
  have hstr : Span m s (stream 17 0 [[]] ls) := by
    rw [show stream 17 0 [[]] ls = descriptorWords s 0 17 0 1 (sizes bs) from stream_eq_metadata s 0 17 0 [[]] bs (by intro x hx;simpa using hx) (fun b h => (hb b h).1),←metaStream_eq];exact hs
  obtain ⟨f,hf,hy⟩:=product_writer_run (ls:=ls) (p:=s) (capture_bound hg (by (clear * - hp hc hl hS hN; omega))) hg hp (hc.trans hl.symm) (by (clear * - hp hc hl hS; omega) ) (by (clear * - hp hc hl hS hN; omega) ) hstr
    (fun L hL => ⟨by have := allocated_lower s 0 bs L hL;simp only [Nat.mul_zero,Nat.zero_add] at this;(clear * - hp hc hl hS this; omega),ht _ hL⟩)
    (layout_mono hlim (flex_layout bs s hlow hb))
  have hh := ticks_bound ([[]]:Table) 0 ls (by decide) (allocated_info s 0 bs (fun b h=>(hb b h).2))
  simp only [hl,hw,hcount,Nat.zero_add] at hh
  have sim := sim_seq (init_regs_run m hg (by (clear * - hp hc hl hS hN; omega))) hf
  exact ⟨f,fun pc=>(sim pc).weaken (Nat.mul_le_mul_right _ (Nat.add_le_add_left hh 2)),by simpa [hcount] using hy⟩



theorem flex_charge {N e : ℕ} (pc : ℕ) (hN:N≤2^e) :
    TriangleMeta.scale pc N ≤ 10*(e+pc+313) ∧ charge pc N ≤ 10*(e+pc+313) := by
  have a := Nat.lt_two_pow_self (n:=pc+300)
  have b : 1≤2^e := Nat.one_le_two_pow
  have c : 1≤2^(pc+300) := Nat.one_le_two_pow
  have u := Nat.mul_le_mul_left (2^e) c
  have v := Nat.mul_le_mul_right (2^(pc+300)) b
  have sz : pc+2*N+300 < 2^(e+pc+303) := by
    rw [show e+pc+303=e+(pc+300)+3 by omega,pow_add,pow_add];norm_num;linarith only [a,hN,u,v]
  have hh := Nat.size_le.mpr sz; have hl := Nat.size_le_size (by (clear * - ; omega) : pc+2*N+64 ≤ pc+2*N+300)
  unfold TriangleMeta.scale charge logLen;(clear * - hh hl; omega)
end TriangleEmit
namespace TriangleEmit



def roomy (n H : ℕ) := (H+1)*2^(16*n+16)
theorem roomy_ok (bs : List Blob) {n H : ℕ} (hb:bs.length≤n) (hw:blobsWidth bs≤9*n) (hc:cardinality bs≤2^(12*n)) :
    stride bs ≤ roomy n H ∧ H < roomy n H ∧ 203 ≤ roomy n H := by
  let x := 2^n
  let y := 2^(12*n)
  have nx : n+1 ≤ x := Nat.lt_two_pow_self
  have hx : 1≤x := Nat.one_le_two_pow
  have hy : 1≤y := Nat.one_le_two_pow
  change cardinality bs ≤ y at hc
  have hprod := Nat.mul_le_mul (by (clear * - hw nx hx; omega) : blobsWidth bs+1 ≤ 10*x) (by (clear * - hy hc; omega) : cardinality bs+1≤2*y)
  have xy := Nat.le_mul_of_pos_right x (by (clear * - hy; omega) : 0<y)
  have e : x*y=2^(13*n) := by dsimp [x,y];rw [←pow_add];congr 1;(clear * - ; omega)
  have hi : x*y≤2^(16*n) := e ▸ Nat.pow_le_pow_right (by decide : 1≤2) (by (clear * - ; omega))
  have room : 65536*2^(16*n) ≤ roomy n H := by unfold roomy;rw [pow_add];norm_num; linarith only [Nat.zero_le (H*(2^(16*n)))]
  have big : 203 ≤ roomy n H := by have := Nat.one_le_two_pow (n:=16*n);(clear * - room this; omega)
  have enough : stride bs ≤ 100*x*y := by unfold stride;linarith only [hb,hw,hprod,nx,hx,xy]
  refine ⟨enough.trans (by linarith only [hi,room]),?_,big⟩
  unfold roomy;have := Nat.le_mul_of_pos_right (H+1) (Nat.two_pow_pos (16*n+16));(clear * - this; omega)

end TriangleEmit

namespace TriangleFirst
open TriangleRAM TriangleRAM.WordTest FasterExactColoring.ThreeColor
open TriangleCover.LocalBlock

def first : Cmd := .seq TriangleDimensions.prologue pairProgram
def blockPC := 0 + TriangleDimensions.prologue.size
def secondPC := TriangleLocal.Pair.endPC program blockPC

def lowCap (n : ℕ) := TriangleLocal.Joint.cap 4096 blockPC secondPC n

def earlyCost (n : ℕ) := TriangleDimensions.budget 0 n (n+4096) +
  pairCharge blockPC (lowCap n) (n+2).size (n%(n+2).size)

abbrev Ready (n : ℕ) (m : Mem) : Prop := Treg20
  (Bounded (lowCap n) m)
  (m 15=0)
  (m 211=(n+2).size)
  (m 213=n/(n+2).size)
  (m 214=n%(n+2).size)
  (m 218=n)
  (TriangleLocal.Pair.Tables m (n+2).size (n%(n+2).size) 4096)

private theorem enough_initial (n b pc pc' : ℕ) : n+4096 ≤ TriangleLocal.Joint.cap b pc pc' n := by
  let x := 2*(n+2)
  have hx : x ≤ x^9 := by simpa only [pow_one] using Nat.pow_le_pow_right (n:=x) (by dsimp [x]; omega) (show 1 ≤ 9 by decide)
  have hn : n ≤ x^9 := le_trans (by dsimp [x]; omega : n ≤ x) hx
  change _ ≤ 2 * TriangleLocal.high (2*TriangleLocal.high b pc n) pc' n
  unfold TriangleLocal.high
  change _ ≤ 2*(2*(b+pc+TriangleLocal.prepare.size+4096+22*x^9)+pc'+TriangleLocal.prepare.size+4096+22*x^9)
  omega



theorem run (n : ℕ) : ∃ m, Ready n m ∧ Runs first 0 (initialMemory [n]) m (earlyCost n) := by
  let k := (n+2).size
  let r := n%k
  let H := lowCap n
  have hp : 0 < k := Nat.size_pos.mpr (by omega)
  have hr : r ≤ k := (Nat.mod_lt n hp).le
  obtain ⟨w,bw,wk,wq,wr,wn,wk',wb,wf,hw⟩ := TriangleDimensions.start n 0
  have wz : w 15=0 := wf 15 (Or.inl (by decide)) (by decide) (by decide)
  have hinit := enough_initial n 4096 blockPC secondPC
  have bh : Bounded H w := fun i => (bw i).trans hinit
  obtain ⟨a,b,c⟩ := TriangleLocal.Joint.cap_ok 4096 blockPC secondPC n k r le_rfl hr
  have pcb := b.pcok
  unfold secondPC at pcb
  obtain ⟨v,bv,tables,vf,run2⟩ := pair_runs blockPC H k r 4096 w bh wz wk' wb wr
    (by decide) a.p16 b.p16 c a.pcok pcb a.p18 b.p18
  have low (i : ℕ) (h : i < 32 ∨ 146 < i) (hl : i < 1024) : v i = w i := vf i h (Or.inl hl) (Or.inl (by (clear * - hl; omega)))
  exact ⟨v,⟨bv,(low _ (Or.inl (by decide)) (by decide)).trans wz,(low _ (Or.inr (by decide)) (by decide)).trans wk,
    (low _ (Or.inr (by decide)) (by decide)).trans wq,(low _ (Or.inr (by decide)) (by decide)).trans wr,
    (low _ (Or.inr (by decide)) (by decide)).trans wn,tables⟩,seq_runs hw run2⟩



theorem poly : ∃ K d : ℕ, ∀ n, lowCap n ≤ K*(n+1)^d ∧ earlyCost n ≤ K*(n+1)^d := by
  obtain ⟨A,hA⟩ := TriangleLocal.Joint.cap_poly 4096 blockPC secondPC
  obtain ⟨C,D,hC⟩ := TriangleLocal.Joint.pair_charge_poly program charge polynomial_charge 4096 blockPC
  refine ⟨A + 6000000000 + C,9+D,fun n => ?_⟩
  have hr : n%(n+2).size ≤ (n+2).size := (Nat.mod_lt n (Nat.size_pos.mpr (by omega))).le
  have p := hC n (n+2).size (n%(n+2).size) le_rfl hr
  change pairCharge blockPC (lowCap n) (n+2).size (n%(n+2).size) ≤ C*(n+1)^D at p
  have w := TriangleDimensions.budget_poly 0 n
  change TriangleDimensions.budget 0 n (n+4096) ≤ 6000000000*(n+1)^2 at w
  have pos : 1 ≤ n+1 := by omega
  have e9 : (n+1)^9 ≤ (n+1)^(9+D) := Nat.pow_le_pow_right pos (by omega)
  have eD : (n+1)^D ≤ (n+1)^(9+D) := Nat.pow_le_pow_right pos (by (clear * - ; omega))
  have e2 : (n+1)^2 ≤ (n+1)^(9+D) := Nat.pow_le_pow_right pos (by (clear * - ; omega))
  constructor
  · exact ((hA n).trans (Nat.mul_le_mul_left _ e9)).trans (Nat.mul_le_mul_right _ (by (clear * - ; omega)))
  · unfold earlyCost
    calc _ ≤ 6000000000*(n+1)^(9+D) + C*(n+1)^(9+D) :=
              Nat.add_le_add (w.trans (Nat.mul_le_mul_left _ e2)) (p.trans (Nat.mul_le_mul_left _ eD))
         _ = (6000000000+C)*(n+1)^(9+D) := (Nat.add_mul ..).symm
         _ ≤ _ := Nat.mul_le_mul_right _ (by (clear * - ; omega))

end TriangleFirst
namespace TriangleKnobs
open TriangleRAM MinrankTW TriangleRAM.WordTest

def flag (r : ℕ) := if r=0 then 0 else 1
@[simp] theorem flag_le (r : ℕ) : flag r ≤ 1 := by unfold flag; split <;> omega

def starts : List Op := [.const 203 1,
  .add 196 211 211,
  .add 196 196 196,
  .add 196 196 196,
  .add 196 196 211,
  .add 197 146 15,
  .add 198 130 203,
  .add 200 214 214,
  .add 200 200 200,
  .add 200 200 200,
  .add 200 200 214,
  .add 201 134 15,
  .sub 202 214 203,
  .sub 202 214 202,
  .add 199 202 213,
  .add 204 218 203,
  .add 204 204 204,
  .add 204 204 204,
  .add 204 204 204,
  .add 204 204 204]
def started (m : Mem) := starts.foldl (fun w op => op.exec w) m
def Fixed (m w : Mem) := ∀ i, (i < 196 ∨ 204 < i) → w i=m i
abbrev Settings (m w : Mem) : Prop := Treg21
  (Fixed m w)
  (w 196 = 9 * m 211)
  (w 197 = m 146)
  (w 199 = flag (m 214) + m 213)
  (w 200 = 9 * m 214)
  (w 201 = m 134)
  (w 202 = flag (m 214))
  (w 203 = 1)

private def noWrite (op : Op) (a : ℕ) : Bool := match op with
  | .const i _ | .add i .. | .sub i .. | .half i _ | .load i _ => a != i
  | .store .. => false
private theorem fixedFold (os : List Op) (m : Mem) (i : ℕ) (h : ∀ op ∈ os, noWrite op i = true) :
    os.foldl (fun w op => op.exec w) m i = m i := by
  induction os generalizing m with
  | nil => rfl
  | cons op os ih =>
    have ne := h op List.mem_cons_self
    have := ih (op.exec m) (fun x hx => h x (List.mem_cons_of_mem _ hx))
    apply this.trans
    cases op <;> simp only [noWrite,bne_iff_ne] at ne <;> first | contradiction | apply Function.update_of_ne ne
private theorem start_spec (m : Mem) (h15 : m 15=0) :
    Settings m (started m) ∧ started m 198=m 130+1 ∧ started m 204=16*(m 218+1) := by
  have fr : Fixed m (started m) := by
    intro i hi
    apply fixedFold
    intro op hop
    simp only [starts,List.mem_cons,List.not_mem_nil,or_false] at hop
    rcases hop with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [noWrite,bne_iff_ne] <;> omega
  have hflag : m 214 - (m 214 - 1) = flag (m 214) := by unfold flag; split <;> omega
  refine ⟨⟨fr,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · change (((((m 211) + (m 211)) + ((m 211) + (m 211))) + (((m 211) + (m 211)) + ((m 211) + (m 211)))) + (m 211)) = 9*m 211
    first | rfl | omega
  · change ((m 146) + (m 15)) = m 146
    first | rfl | omega
  · change (((m 214) - ((m 214) - 1)) + (m 213)) = flag (m 214)+m 213
    first | rfl | omega
  · change (((((m 214) + (m 214)) + ((m 214) + (m 214))) + (((m 214) + (m 214)) + ((m 214) + (m 214)))) + (m 214)) = 9*m 214
    first | rfl | omega
  · change ((m 134) + (m 15)) = m 134
    first | rfl | omega
  · change ((m 214) - ((m 214) - 1)) = flag (m 214)
    exact hflag
  · change 1 = 1
    first | rfl | omega
  · change ((m 130) + 1) = m 130+1
    first | rfl | omega
  · change ((((((m 218) + 1) + ((m 218) + 1)) + (((m 218) + 1) + ((m 218) + 1))) + ((((m 218) + 1) + ((m 218) + 1)) + (((m 218) + 1) + ((m 218) + 1)))) + (((((m 218) + 1) + ((m 218) + 1)) + (((m 218) + 1) + ((m 218) + 1))) + ((((m 218) + 1) + ((m 218) + 1)) + (((m 218) + 1) + ((m 218) + 1))))) = 16*(m 218+1)
    first | rfl | omega

end TriangleKnobs
namespace TriangleKnobs
open TriangleRAM MinrankTW TriangleRAM.WordTest

def loopBody := Cmd.seq (.op (.add 198 198 198)) (.op (.sub 204 204 203))
def loop := Cmd.whileNZ 204 loopBody

def tick (pc e : ℕ) := 40*(pc+e+300)

def boundedLog {x e : ℕ} (h : x ≤ 2^e) : logLen x ≤ e+2 := by
  have h1 : x < 2^(e+1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n:=e); omega
  exact Nat.add_le_add_right (Nat.size_le.mpr h1) 1

private theorem jumpBound (m : Mem) (pc e : ℕ) (h : m 204 ≤ 2^e) :
    jc 204 (pc+loop.size) m ≤ pc+e+300 := by
  have hh := boundedLog h
  have hpc := logLen_num (pc+loop.size)
  change logLen (pc+4) ≤ pc+4+1 at hpc
  change 1 + 9 + logLen (pc+4) + logLen (m 204) ≤ _
  omega

theorem run_loop (m : Mem) (pc e N k : ℕ) (hk : m 204=k) (ho : m 203=1) (hz : m 15=0)
    (hm : Bounded N m) (hN : N ≤ 2^e) (hpow : m 198*2^k ≤ N) : ∃ w,
    Bounded N w ∧ w 198=m 198*2^k ∧ w 204=0 ∧
    (∀ i, i≠198 → i≠204 → w i=m i) ∧ Runs loop pc m w ((k+1)*tick pc e) := by
  induction k generalizing m with
  | zero =>
    refine ⟨m,hm,by simp only [pow_zero, mul_one],hk,fun _ _ _=>rfl,?_⟩
    apply (while_zero (b:=loopBody) (pc:=pc) hk).weaken
    have := jumpBound m pc e ((hm _).trans hN)
    change jc 204 (pc+loop.size) m ≤ (0+1)*tick pc e
    simp only [Nat.zero_add,Nat.one_mul,tick];(clear * - this; omega)
  | succ k ih =>
    let a := Function.update m 198 (m 198 + m 198)
    let b := Function.update a 204 (m 204-1)
    have h2 : m 198+m 198 ≤ N := by
      have hp : 1 ≤ 2^k := Nat.one_le_two_pow
      have hm1 := Nat.mul_le_mul_left (m 198 + m 198) hp
      rw [pow_succ] at hpow
      linarith only [hm1,hpow]
    have ba : Bounded N a := by intro i; simp only [a,Function.update_apply]; split <;> first | exact h2 | exact hm _
    have bb : Bounded N b := by intro i; simp only [b,Function.update_apply]; split <;> first | exact (Nat.sub_le ..).trans (hm _) | exact ba _
    have eff1 : (Op.add 198 198 198).exec m=a := rfl
    have eff2 : (Op.sub 204 204 203).exec a=b := by simp only [exec_sub, ne_eq, Nat.reduceEqDiff, not_false_eq_true, Function.update_of_ne, ho, a, b]
    have ha := op_runs (Op.add 198 198 198) (pc+1) m
    have hb := op_runs (Op.sub 204 204 203) (pc+1+1) a
    rw [eff1] at ha; rw [eff2] at hb
    have body := seq_runs ha hb
    have c1 := (Op.add 198 198 198).cost_le m (K:=e+12) (by
      intro x hx; simp only [Op.words, List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hx; rcases hx with rfl|rfl|rfl
      · change 9 ≤ _;(clear * - ; omega)
      · have := boundedLog ((hm 198).trans hN); (clear * - this; omega)
      · have := boundedLog (h2.trans hN); (clear * - this; omega))
    have c2 := (Op.sub 204 204 203).cost_le a (K:=e+12) (by
      intro x hx; simp only [Op.words, List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hx; rcases hx with rfl|rfl|rfl|rfl|rfl
      · change 9 ≤ _;(clear * - ; omega)
      · change 9 ≤ _;(clear * - ; omega)
      · have := boundedLog ((ba 204).trans hN); (clear * - this; omega)
      · have := boundedLog ((ba 203).trans hN); (clear * - this; omega)
      · have := boundedLog (((Nat.sub_le (a 204) (a 203)).trans (ba 204)).trans hN); (clear * - this; omega))
    have z : b 15=0 := by simp only [ne_eq, Nat.reduceEqDiff, not_false_eq_true, Function.update_of_ne, hz, b, a]
    have o : b 203=1 := by simp only [ne_eq, Nat.reduceEqDiff, not_false_eq_true, Function.update_of_ne, ho, b, a]
    have kb : b 204=k := by simp only [hk, add_tsub_cancel_right, Function.update_self, b]
    have val : b 198*2^k = m 198*2^(k+1) := by simp only [ne_eq, Nat.reduceEqDiff, not_false_eq_true, Function.update_of_ne, Function.update_self, pow_succ, b, a];ring
    obtain ⟨w,bw,hv,hw,fr,rec⟩ := ih b kb o z bb (val.symm ▸ hpow)
    refine ⟨w,bw,hv.trans val,hw,fun i hI hJ => (fr i hI hJ).trans (by simp only [ne_eq, hJ, not_false_eq_true, Function.update_of_ne, hI, b, a]),?_⟩
    apply (while_step (b:=loopBody) (pc:=pc) (m:=m) (m':=b) (show m 204 ≠ 0 by (clear * - hk kb; omega)) z body rec).weaken
    have j := jumpBound m pc e ((hm _).trans hN)
    have back : jc 15 pc b ≤ pc+20 := by simp only [jc,z]; have := logLen_num pc; change 1+5+logLen pc+1 ≤ pc+20; (clear * - this; omega)
    change jc 204 (pc+loop.size) m + ((Op.add 198 198 198).cost m + (Op.sub 204 204 203).cost a) + jc 15 pc b + (k+1)*tick pc e ≤ _
    rw [show (k+1+1)*tick pc e = (k+1)*tick pc e + tick pc e by ring]; unfold tick at *; (clear * - c1 c2 j back; omega)

end TriangleKnobs
namespace TriangleKnobs
open TriangleRAM TriangleRAM.WordTest MinrankTW

def setting : Cmd := .seq (linear starts) loop
def strideValue (n lowEnd : ℕ) := (lowEnd+1)*2^(16*n+16)
def cap (n H lowEnd : ℕ) := max (16*(H+1)+300) (strideValue n lowEnd)
def exponent (n H : ℕ) := 16*(H+1)+300+16*(n+1)
def knobCost (pc H n : ℕ) := 13*(H+301)*3^starts.length + (16*(n+1)+1)*tick (pc+starts.length) (exponent n H)

theorem cap_exp (n H lowEnd : ℕ) (he : lowEnd≤H) : cap n H lowEnd ≤ 2^(exponent n H) := by
  apply max_le
  · have p := (Nat.lt_two_pow_self (n:=16*(H+1)+300)).le
    exact p.trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 16*(H+1)+300 ≤ exponent n H by unfold exponent; omega))
  · have p : lowEnd+1 ≤ 2^(16*(H+1)+300) := (show lowEnd+1 ≤ 16*(H+1)+300 by omega).trans (Nat.lt_two_pow_self.le)
    unfold strideValue exponent
    rw [pow_add (2:ℕ) (16*(H+1)+300) (16*(n+1)),Nat.mul_add 16 n 1,Nat.mul_one]
    exact Nat.mul_le_mul_right _ p

private theorem start_bounded {m : Mem} {H : ℕ} (hm : Bounded H m) (hz : m 15=0) : Bounded (16*(H+1)+300) (started m) := by
  obtain ⟨s,base,count⟩ := start_spec m hz
  obtain ⟨fr,ful,nful,tot,remw,nrem,npartial,one⟩ := s
  have A := hm 211; have B := hm 146; have C := hm 130; have D := hm 213; have E := hm 214; have F := hm 134; have G := hm 218; have T := flag_le (m 214)
  intro i
  by_cases hi : i < 196 ∨ 204 < i
  · rw [fr i hi]; exact (hm i).trans (by (clear * - ; omega))
  · push Not at hi; obtain ⟨lo,up⟩ := hi
    interval_cases i <;> omega

theorem run_setting (pc H : ℕ) (m : Mem) (hm : Bounded H m) (hz : m 15=0) : ∃ w,
    Settings m w ∧ w 198 = strideValue (m 218) (m 130) ∧ w 204 = 0 ∧
    Bounded (cap (m 218) H (m 130)) w ∧ Runs setting pc m w (knobCost pc H (m 218)) := by
  obtain ⟨s,base,count⟩ := start_spec m hz
  let n := m 218
  let e := exponent n H
  let N := cap n H (m 130)
  have bN : Bounded N (started m) := fun i => (start_bounded hm hz i).trans (Nat.le_max_left ..)
  have ez := cap_exp n H (m 130) (hm _)
  have high : started m 198 * 2^(16*(n+1)) = strideValue n (m 130) := by rw [base,Nat.mul_add,Nat.mul_one];rfl
  obtain ⟨w,bw,hw,hz',fr,rr⟩ := run_loop (started m) (pc+(linear starts).size) e N (16*(n+1)) count s.one
    ((s.frame 15 (by decide)).trans hz) bN ez (high ▸ Nat.le_max_right ..)
  have out : Settings m w := by
    refine ⟨fun i h => (fr i (by (clear * - h; omega)) (by (clear * - h; omega))).trans (s.frame i h), ?_,?_,?_,?_,?_,?_,?_⟩
    · exact (fr 196 (by decide) (by decide)).trans s.fullWidth
    · exact (fr 197 (by decide) (by decide)).trans s.fullCount
    · exact (fr 199 (by decide) (by decide)).trans s.total
    · exact (fr 200 (by decide) (by decide)).trans s.remWidth
    · exact (fr 201 (by decide) (by decide)).trans s.remCount
    · exact (fr 202 (by decide) (by decide)).trans s.remBlocks
    · exact (fr 203 (by decide) (by decide)).trans s.one
  refine ⟨w,out,hw.trans high,hz',bw,?_⟩
  apply (seq_runs (linear_runs starts pc m) rr).weaken
  have cost := linear_pre_bound starts (h:=H+300) (m:=m) (fun i=>(hm i).trans (by (clear * - ; omega))) (fun p hp x hx =>
    (show ∀ p ∈ starts, ∀ x ∈ literals p, x ≤ 300 by decide) p hp x hx |>.trans (by (clear * - ; omega)))
  change linearCost starts m + _ ≤ _
  simp only [linear_size,knobCost]; exact Nat.add_le_add_right cost _



theorem cost_poly (pc H n K d : ℕ) (hh : H ≤ K*(n+1)^d) :
    knobCost pc H n ≤ (13*3^starts.length*(K+301)+17*40*(16*K+pc+starts.length+1000))*(n+1)^(d+2) := by
  let X := n+1
  let A := X^d
  have x : 1 ≤ X := by dsimp [X]; omega
  have a : 1 ≤ A := Nat.one_le_pow d X x
  have h : H ≤ K*A := hh
  have hA : H+301 ≤ (K+301)*A := by linarith only [h,a]
  have hAx : A ≤ A*X := by simpa using Nat.mul_le_mul_left A x
  have hxA : X ≤ A*X := by simpa using Nat.mul_le_mul_right X a
  have hxAx : A ≤ A*X*X := hAx.trans (by simpa using Nat.mul_le_mul_left (A*X) x)
  have hK := Nat.mul_le_mul_left (16*K) hAx
  have P : pc+starts.length+exponent n H+300 ≤ (16*K+pc+starts.length+1000)*(A*X) := by
    change pc+starts.length+(16*(H+1)+300+16*X)+300 ≤ _
    have h5 : 1≤A*X := a.trans hAx
    have hm := Nat.mul_le_mul_left (pc+starts.length+620) h5
    linarith only [h,hK,hxA,hm,h5]
  have hi : 16*X+1 ≤ 17*X := by (clear * - x; omega)
  have hpre := (Nat.mul_le_mul_left (13*3^starts.length) hA).trans (show _ ≤ (13*3^starts.length*(K+301))*(A*X*X) by
    have := Nat.mul_le_mul_left (13*3^starts.length*(K+301)) hxAx
    linarith only [this])
  have hloop := Nat.mul_le_mul hi (Nat.mul_le_mul_left 40 P)
  have result := Nat.add_le_add hpre hloop
  unfold knobCost tick
  rw [pow_add, pow_two]; change _ ≤ _ * (A * (X*X))
  change 13*(H+301)*3^starts.length + (16*X+1)*(40*(pc+starts.length+exponent n H+300)) ≤ _
  linarith only [result]

end TriangleKnobs
namespace TriangleKnobs
open TriangleRAM TriangleRAM.WordTest



def globalExp (n H : ℕ) := exponent n H+2*n+30
def globalCap (n H : ℕ) := 2^(globalExp n H)

theorem fits_global (n H lowEnd : ℕ) (hl : lowEnd≤H) :
    cap n H lowEnd ≤ globalCap n H ∧ (2*n+8)*strideValue n lowEnd ≤ globalCap n H := by
  have a := cap_exp n H lowEnd hl
  have b := (Nat.le_max_right (16*(H+1)+300) (strideValue n lowEnd)).trans a
  have c : 2*n+8 ≤ 2^(2*n+30) := (by omega : 2*n+8 ≤ 2*n+30).trans (Nat.lt_two_pow_self.le)
  have h : exponent n H ≤ globalExp n H := by unfold globalExp;omega
  refine ⟨a.trans (Nat.pow_le_pow_right (by decide) h),?_⟩
  calc _ ≤ 2^(2*n+30)*2^(exponent n H) := Nat.mul_le_mul c b
       _ = globalCap n H := by rw [←pow_add];unfold globalCap globalExp; congr 1;omega

theorem global_exp_poly (K d n H : ℕ) (hh : H ≤ K*(n+1)^d) :
    globalExp n H ≤ (16*K+400)*(n+1)^(d+1) := by
  have x : 1 ≤ n+1 := by omega
  have y : 1 ≤ (n+1)^d := one_le_pow₀ x
  have m := Nat.mul_le_mul_left ((n+1)^d) x
  have p := Nat.mul_le_mul_left (n+1) y
  have q := Nat.mul_le_mul_left K (show (n+1)^d ≤ (n+1)^d*(n+1) by simpa using m)
  dsimp only [globalExp,exponent]; rw [pow_succ]
  linarith only [p,q,hh]

theorem payload_fits {k n lowEnd count : ℕ} (hk : k ≤ n+2) (hc : count ≤ lowEnd) :
    9*k*count ≤ strideValue n lowEnd := by
  have hn := Nat.lt_two_pow_self (n:=16*n+16)
  have hp : 9*k ≤ 2^(16*n+16) := by
    by_cases h : n=0
    · subst n;norm_num at hk ⊢;omega
    · have h9 : 9*k ≤ 16*n+16 := by omega
      omega
  exact (Nat.mul_le_mul hp (by omega : count ≤ lowEnd+1)).trans_eq (Nat.mul_comm ..)
end TriangleKnobs
namespace TriangleKnobs
open TriangleRAM TriangleRAM.WordTest TriangleIntegration TriangleCover TriangleEmit FasterExactColoring.ThreeColor

abbrev Warm (n s N : ℕ) (w : TriangleRAM.Mem) : Prop := Treg22
  (Good w N)
  (w 15=0)
  (w 211=(n+2).size)
  (w 213=n/(n+2).size)
  (w 214=n%(n+2).size)
  (w 218=n)
  (TriangleLocal.Pair.Tables w (w 211) (w 214) 4096)
  (w 198=s)
  (s=TriangleEmit.roomy n (w 130))
  (w 199=flag (w 214)+w 213)
  (w 202=flag (w 214))
  (w 196=9*w 211)
  (w 197=(Words.table (w 211)).length)
  (w 200=9*w 214)
  (w 201=(Words.table (w 214)).length)
  (w 130 < s)
  (stride (blobs n) ≤ s)
  (4096 ≤ s)
  ((2*n+8)*s ≤ N)
  (9*w 211*(Words.table (w 211)).length ≤ s)
  (9*w 214*(Words.table (w 214)).length ≤ s)

private theorem table_copy {m w : TriangleRAM.Mem} {k r : ℕ} (T : TriangleLocal.Pair.Tables m k r 4096)
    (s : Settings m w) : TriangleLocal.Pair.Tables w k r 4096 := by
  have p := s.frame 145 (by decide);have q := s.frame 133 (by decide); have u := s.frame 130 (by decide)
  refine ⟨p ▸ T.firstBase,(s.frame 146 (by decide)).trans T.firstCount,?_,?_,(s.frame 134 (by decide)).trans T.secondCount,?_,?_,u ▸ T.high⟩
  · rw [p]; intro i hi; exact (s.frame (m 145+i) (Or.inr (by have := T.firstBase; (clear * - this; omega)))).trans (T.firstWords i hi)
  · simpa [p,q] using T.separate
  · rw [q]; intro i hi;exact (s.frame (m 133+i) (Or.inr (by have := T.firstBase;have := T.separate; omega))).trans (T.secondWords i hi)
  · simpa [u,q] using T.free

private theorem blob_room (n H : ℕ) : stride (blobs n) ≤ strideValue n H ∧ H < strideValue n H ∧ 203 ≤ strideValue n H := by
  obtain ⟨hc,hw,_⟩ := TriangleIntegration.shape n
  have hb : (blobs n).length ≤ n := by simpa [layers,allocate_count] using hc
  have hwide : blobsWidth (blobs n) = 9*n := by simpa [layers,allocate_width] using hw
  have hd : (result [[]] (layers n)).length = cardinality (blobs n) := by simp only [layers, allocated_rows, List.length_cons, List.length_nil, zero_add, one_mul]
  rw [decode_result,List.length_map] at hd
  exact roomy_ok _ hb hwide.le (hd ▸ TriangleIntegration.card_bound n)


theorem after_first (pc n : ℕ) (m : TriangleRAM.Mem) (ready : TriangleFirst.Ready n m) :
    ∃ w, Warm n (strideValue n (m 130)) (globalCap n (TriangleFirst.lowCap n)) w ∧
      Runs setting pc m w (knobCost pc (TriangleFirst.lowCap n) n) := by
  obtain ⟨w,S,WS,_,B,R⟩ := run_setting pc _ m ready.bounded ready.zero
  have hz := (S.frame 15 (by decide)).trans ready.zero
  have hk := (S.frame 211 (by decide)).trans ready.width
  have hq := (S.frame 213 (by decide)).trans ready.quot
  have hr := (S.frame 214 (by decide)).trans ready.rem
  have hn := (S.frame 218 (by decide)).trans ready.input
  have fT := table_copy ready.tables S
  have Hs := blob_room n (m 130)
  have HC := fits_global n _ (m 130) (ready.bounded _)
  rw [ready.input] at R B WS
  have f1 := ready.tables.firstBase
  have f2 := ready.tables.separate
  have f3 := ready.tables.free
  have hl : 4096 ≤ m 130 := by (clear * - f1 f2 f3; omega)
  have kd : (n+2).size ≤ n+2 := Nat.size_le.mpr Nat.lt_two_pow_self
  have rd : n%(n+2).size ≤ n+2 := (Nat.mod_lt _ (Nat.size_pos.mpr (by (clear * - hn; omega) : 0<n+2))).le.trans kd
  have hfull := payload_fits (n:=n) (lowEnd:=m 130) (count:=(Words.table (n+2).size).length) kd (by (clear * - f1 f2 f3; omega))
  have hrem := payload_fits (n:=n) (lowEnd:=m 130) (count:=(Words.table (n%(n+2).size)).length) rd (by (clear * - f3; omega))
  refine ⟨w,⟨(fun i=>(B i).trans HC.1),hz,hk,hq,hr,hn,?_,WS,?_,?_,?_,?_,?_,?_,?_,?_,Hs.1,by (clear * - Hs f3 hl; omega),HC.2,?_,?_⟩,R⟩
  · simpa only [hk,hr] using fT
  · rw [S.frame 130 (by decide)];rfl
  · simpa only [S.frame 214 (by decide),S.frame 213 (by decide)] using S.total
  · simpa only [S.frame 214 (by decide)] using S.remBlocks
  · simpa only [S.frame 211 (by decide)] using S.fullWidth
  · simpa only [hk] using S.fullCount.trans ready.tables.firstCount
  · simpa only [S.frame 214 (by decide)] using S.remWidth
  · simpa only [hr] using S.remCount.trans ready.tables.secondCount
  · simpa only [S.frame 130 (by decide)] using Hs.2.1
  · simpa only [hk] using hfull
  · simpa only [hr] using hrem

def earlyAndSetting : Cmd := .seq TriangleFirst.first setting

theorem warm_run : ∃ K d : ℕ, ∀ n, ∃ m s N, Warm n s N m ∧ N ≤ 2^(K*(n+1)^d) ∧
    Runs earlyAndSetting 0 (initialMemory [n]) m (K*(n+1)^d) := by
  obtain ⟨A,D,hA⟩ := TriangleFirst.poly
  let C := 13*3^starts.length*(A+301)+17*40*(16*A+TriangleFirst.first.size+starts.length+1000)
  refine ⟨(16*A+400)+(A+C),D+2,fun n=>?_⟩
  obtain ⟨a,ha,hfirst⟩ := TriangleFirst.run n
  obtain ⟨b,hb,hsetting⟩ := after_first (0+TriangleFirst.first.size) n a ha
  have poly := hA n
  have price : knobCost (0+TriangleFirst.first.size) (TriangleFirst.lowCap n) n ≤ C*(n+1)^(D+2) := by simpa [C] using cost_poly TriangleFirst.first.size _ n A D poly.1
  have e1 := global_exp_poly A D n _ poly.1
  have exp_le : globalExp n (TriangleFirst.lowCap n) ≤ ((16*A+400)+(A+C))*(n+1)^(D+2) :=
    e1.trans (Nat.mul_le_mul (by (clear * - ; omega)) (Nat.pow_le_pow_right (by (clear * - ; omega)) (by (clear * - ; omega))))
  have early := poly.2.trans (Nat.mul_le_mul_left A (Nat.pow_le_pow_right (by (clear * - ; omega) : 1 ≤ n+1) (by (clear * - ; omega) : D≤D+2)))
  refine ⟨b,_,_,hb,Nat.pow_le_pow_right (by decide) exp_le,(seq_runs hfirst hsetting).weaken ?_⟩
  rw [Nat.add_mul,Nat.add_mul A C];(clear * - price early; omega)

end TriangleKnobs
namespace TriangleRelocate

theorem caller_cost (ops : List TriangleRAM.Op) (pc h : ℕ) (m : M) (hg : Good h m) (hl : ops.length ≤ 40)
    (ha : ∀ p ∈ ops, ∀ v ∈ literals p, v ≤ h) : TriangleRAM.linearCost ops m ≤ ops.length*40*TriangleEmit.charge pc h := by
  exact (cost_small ops pc hg hl ha).trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (bit_charge pc h))
theorem caller_jump {h pc i dest : ℕ} {m : M} (hi : i ≤ 4096) (hd : dest ≤ pc) (hg : Good h m) :
    TriangleRAM.jc i dest m ≤ 40*TriangleEmit.charge pc h := (jump_bound hi hd hg).trans (bit_charge pc h)
theorem caller_length (k : ℕ) : (TriangleIntegration.localRows k).flatten.length = 9*k*(TriangleCover.Words.table k).length := by
  rw [←TriangleIntegration.raw_table,←List.flatMap_def]
  generalize TriangleCover.Words.table k=ws
  induction ws with
  | nil => simp only [List.flatMap_nil, List.length_nil, mul_zero]
  | cons x xs ih => simp only [List.flatMap_cons, List.length_append, expand_length, ih, List.length_cons, Nat.mul_succ, Nat.add_comm, Nat.add_left_cancel_iff]
end TriangleRelocate
namespace TriangleTransfer
open TriangleRAM TriangleEmit TriangleIntegration TriangleCover MinrankTW
abbrev M := TriangleRAM.Mem
abbrev G := TriangleRelocate.Good
def sr (full : Bool) := if full then 145 else 133
def cr (full : Bool) := if full then 146 else 134
def kr (full : Bool) := if full then 211 else 214
def nr (full : Bool) := if full then 213 else 202
def clean (i : ℕ) := (i < 160 ∨ 179 < i) ∧ (i < 230 ∨ 233 < i) ∧ (i < 2048 ∨ 2192 ≤ i)
def Frame (m w : M) (lo hi : ℕ) := ∀ i, clean i → (i < lo ∨ hi ≤ i) → w i=m i
def ops (f : Bool) : List Op := [.add 160 (sr f) 15,.add 161 (cr f) 15,.add 162 230 15,.add 163 (kr f) 15,
  .add 230 230 232,.sub 231 231 233]
def micro (ops : List Op) (m : M) := ops.foldl (fun w a => a.exec w) m
def body (f : Bool) := Cmd.seq (linear (ops f)) TriangleRelocate.encoder
def loop (f : Bool) := Cmd.whileNZ 231 (body f)
def units (n : ℕ) := 53680*(4*(n+1))^6 + 400

theorem clean_src (f : Bool) : clean (sr f) ∧ clean (cr f) ∧ clean (kr f) ∧ clean (nr f) := by cases f <;> simp [clean,sr,cr,kr,nr]
private theorem setup (f : Bool) (m : M) (z : m 15=0) :
    let v := micro (ops f) m
    v 160 = m (sr f) ∧ v 161=m (cr f) ∧ v 162=m 230 ∧ v 163=m (kr f) ∧ v 230=m 230+m 232 ∧ v 231=m 231-m 233 ∧
    (∀ i, (i < 160 ∨ 163 < i) → i≠230 → i≠231 → v i=m i) := by
  cases f <;> simp [micro,ops,sr,cr,kr,z,Function.update_apply] <;> grind
private theorem opbx (f : Bool) : ∀ p ∈ ops f, ∀ v ∈ TriangleRelocate.literals p, v ≤ 4096 := by cases f <;> decide
private theorem charge_mono (a b H : ℕ) (hle : a ≤ b) : charge a H ≤ charge b H := by
  unfold charge;apply Nat.mul_le_mul_left;apply Nat.add_le_add_right;unfold logLen;apply Nat.add_le_add_right;apply Nat.size_le_size;omega

theorem once (f : Bool) (pc cap N n k a ptr gap rem : ℕ) (m : M)
    (endpc : pc+(body f).size ≤ cap) (H : 4096 ≤ N) (Gm : G N m) (z : m 15=0) (one : m 233=1)
    (src : m (sr f)=a) (cnt : m (cr f)=(Words.table k).length) (wi : m (kr f)=k)
    (dp : m 230=ptr) (dg : m 232=gap) (rg : m 231=rem)
    (lo : 4096 ≤ a) (srcEnd : a+(Words.table k).length ≤ ptr) (nextOk : ptr+gap ≤ N)
    (slot : 9*k*(Words.table k).length ≤ gap) (hk : k≤(n+2).size) (data : Span m a (Words.table k)) :
    ∃ w, G N w ∧ Frame m w ptr (ptr+gap) ∧ Span w ptr (localRows k).flatten ∧
      w 230=ptr+gap ∧ w 231=rem-1 ∧ w 232=gap ∧ w 233=1 ∧
      Runs (body f) pc m w ((units n-80)*charge cap N) := by
  let v:=micro (ops f) m
  obtain ⟨A,B,C,D,E,F,fr⟩ := setup f m z
  change v 160=_ at A;change v 161=_ at B;change v 162=_ at C;change v 163=_ at D;change v 230=_ at E;change v 231=_ at F
  have fr' (i : ℕ) (hi : (i < 160 ∨ 163 < i)) (h230 : i≠230) (h231 : i≠231) : v i=m i := fr i hi h230 h231
  have Gv : G N v := by
    intro i
    by_cases hi : i=160 ∨ i=161 ∨ i=162 ∨ i=163 ∨ i=230 ∨ i=231
    · rcases hi with h|h|h|h|h|h <;> subst i
      · exact A ▸ Gm _
      · exact B ▸ Gm _
      · exact C ▸ Gm _
      · exact D ▸ Gm _
      · simpa [E,dp,dg] using nextOk
      · rw [F]; exact (Nat.sub_le ..).trans (Gm _)
    · rw [fr' _ (by (clear * - hi; omega)) (by (clear * - hi; omega)) (by (clear * - hi; omega))];exact Gm _
  have cc := TriangleRelocate.caller_cost (ops f) cap N m Gm (by cases f <;> decide) (fun p hp v hv => (opbx f p hp v hv).trans H)
  have run0 := (linear_runs (ops f) pc m).weaken cc
  obtain ⟨w,Gw,fw,payload,_,_,_,r⟩ := TriangleRelocate.encode_table (pc+(linear (ops f)).size) N k a ptr v H Gv lo (by (clear * - src cnt dp lo srcEnd A B C; omega)) (by (clear * - src cnt dp dg srcEnd nextOk A B C E; omega)) (by (clear * - dp dg nextOk slot C E; omega)) (Or.inl srcEnd)
    ((fr' 15 (by decide) (by decide) (by decide)).trans z) (A.trans src) (B.trans cnt) (C.trans dp) (D.trans wi)
    (span_ext data (fun i hi _ => (fr' i (by (clear * - src lo A hi; omega)) (by (clear * - src lo A hi; omega)) (by (clear * - src lo A hi; omega))).symm))
  have fw' (i : ℕ) (hc : TriangleRelocate.scratch i) (iC : i < 2048 ∨ 2192 ≤ i) (inO : i < ptr ∨ ptr+gap ≤ i) : w i=v i :=
    fw i hc iC (by omega)
  refine ⟨w,Gw,fun i hcl io => (fw' _ hcl.1 hcl.2.2 io).trans (fr' _ (by rcases hcl.1 with h|h <;> (clear * - h; omega)) (by rcases hcl.2.1 with h|h <;> (clear * - h; omega)) (by rcases hcl.2.1 with h|h <;> (clear * - h; omega))), payload,?_,?_,?_,?_,?_⟩
  · rw [fw' 230 (by decide) (by decide) (by omega),E,dp,dg]
  · rw [fw' 231 (by decide) (by decide) (by omega),F,rg,one]
  · rw [fw' 232 (by decide) (by decide) (by omega),fr' 232 (by decide) (by decide) (by decide),dg]
  · rw [fw' 233 (by decide) (by decide) (by omega),fr' 233 (by decide) (by decide) (by decide),one]
  · apply (seq_runs run0 r).weaken
    have hpc : pc+(linear (ops f)).size+TriangleRelocate.encoder.size ≤ cap := by simpa [body,Cmd.size,Nat.add_assoc] using endpc
    have cost := Nat.mul_le_mul (TriangleRelocate.units_poly hk) (charge_mono _ _ N hpc)
    have ht : (ops f).length=6 := by cases f <;> rfl
    rw [ht];change _ ≤ (53680*(4*(n+1))^6+400-80)*charge cap N
    rw [show 53680*(4*(n+1))^6+400-80=53680*(4*(n+1))^6+320 by (clear * - ; omega), Nat.add_mul (53680*(4*(n+1))^6) 320];(clear * - cost; omega)
end TriangleTransfer
namespace TriangleTransfer
open TriangleRAM TriangleEmit TriangleIntegration TriangleCover MinrankTW
private theorem src_lt (f : Bool) : sr f < 4096 ∧ cr f < 4096 ∧ kr f < 4096 ∧ nr f < 4096 := by cases f <;> decide

theorem run_loop (f : Bool) (pc cap N n k a gap : ℕ) (endpc : pc+(loop f).size ≤ cap)
    (H : 4096 ≤ N) (lo : 4096 ≤ a) (slot : 9*k*(Words.table k).length ≤ gap) (hk : k≤(n+2).size) :
    ∀ (rem ptr : ℕ) (m : M), G N m → m 15=0 → m 233=1 → m (sr f)=a → m (cr f)=(Words.table k).length → m (kr f)=k →
    m 230=ptr → m 232=gap → m 231=rem → a+(Words.table k).length ≤ ptr → ptr+rem*gap ≤ N → Span m a (Words.table k) →
    ∃ w, G N w ∧ Frame m w ptr (ptr+rem*gap) ∧ (∀ j < rem, Span w (ptr+j*gap) (localRows k).flatten) ∧
      w 230=ptr+rem*gap ∧ w 232=gap ∧ w 233=1 ∧ Runs (loop f) pc m w ((rem*units n+40)*charge cap N) := by
  intro rem
  induction rem with
  | zero =>
    intro ptr m Gm z one src cnt kw dp dg rg srcEnd Nend data
    refine ⟨m,Gm,fun _ _ _ => rfl,by simp only [not_lt_zero, IsEmpty.forall_iff, implies_true],by simpa using dp,dg,one,?_⟩
    simpa only [loop,Nat.zero_mul,Nat.zero_add] using (while_zero (b:=body f) (pc:=pc) rg).weaken (TriangleRelocate.caller_jump (by decide) endpc Gm)
  | succ rem ih =>
    intro ptr m Gm z one src cnt kw dp dg rg srcEnd Nend data
    rw [Nat.succ_mul] at Nend
    have hb : pc+1+(body f).size ≤ cap := by change pc+(1+(body f).size+1) ≤ cap at endpc; (clear * - endpc; omega)
    obtain ⟨v,Gv,fr,payload,vdp,vrg,vdg,vone,run⟩ := once f (pc+1) cap N n k a ptr gap (rem+1) m hb H Gm z one src cnt kw dp dg rg lo srcEnd (by (clear * - dg Nend; omega)) slot hk data
    have fl (i : ℕ) (hc : clean i) (hi : i < 4096) : v i=m i := fr i hc (Or.inl (by (clear * - lo src cnt dg srcEnd vdp vdg hi; omega)))
    have vz : v 15=0 := (fl 15 (by simp only [clean, Nat.reduceLT, or_false, Nat.reduceLeDiff, and_self]) (by decide)).trans z
    have ds : Span v a (Words.table k) := span_ext data (fun i hi hj => (fr i (by unfold clean;(clear * - lo src hi; omega)) (Or.inl (by (clear * - src dg srcEnd vdp vdg hj; omega)))).symm)
    obtain ⟨w,Gw,fr',ps,wd,wg,wone,hrun⟩ := ih (ptr+gap) v Gv vz vone
      ((fl _ (clean_src f).1 (src_lt f).1).trans src) ((fl _ (clean_src f).2.1 (src_lt f).2.1).trans cnt)
      ((fl _ (clean_src f).2.2.1 (src_lt f).2.2.1).trans kw) vdp vdg (by (clear * - vrg; omega)) (by (clear * - src dg srcEnd vdp vdg; omega)) (by (clear * - dg Nend vdp; omega)) ds
    have keq : ptr+(rem+1)*gap = ptr+gap+rem*gap := by ring
    refine ⟨w,Gw, fun i hc ho => (fr' i hc (by rw [keq] at ho;(clear * - dg vdp vdg wd wg keq ho; omega))).trans (fr i hc (by rw [keq] at ho;(clear * - dg vdp vdg wd wg keq ho; omega))),?_,keq.symm ▸ wd,wg,wone,?_⟩
    · intro j hj;cases j with
      | zero => simp only [Nat.zero_mul,Nat.add_zero];apply span_ext payload
                intro i hi hj; rw [TriangleRelocate.caller_length] at hj
                exact (fr' i (by unfold clean;omega) (Or.inl (by (clear * - slot dg vdp vdg wd wg keq hj; omega)))).symm
      | succ j => simpa [Nat.succ_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ps j (by (clear * - hj; omega))
    · apply (while_step (pc:=pc) (show m 231≠0 by (clear * - rg; omega)) vz run hrun).weaken
      have ch := TriangleRelocate.caller_jump (i:=231) (m:=m) (by decide) endpc Gm
      have cb := TriangleRelocate.caller_jump (i:=15) (m:=v) (by decide) (show pc ≤ cap by (clear * - endpc; omega)) Gv
      have t : 80 ≤ units n := by unfold units;(clear * - ; omega)
      have e : ((rem+1)*units n+40)*charge cap N = (rem*units n+40)*charge cap N+(units n-80)*charge cap N+80*charge cap N := by
        rw [←Nat.add_mul,←Nat.add_mul];apply congrArg (· * charge cap N);rw [Nat.succ_mul];(clear * - t; omega)
      rw [e];change jc 231 (pc+(loop f).size) m+_+_+_ ≤ _;(clear * - ch cb; omega)
end TriangleTransfer
namespace TriangleTransfer
open TriangleRAM TriangleEmit TriangleIntegration TriangleCover MinrankTW

def beginOps : List Op := [.add 230 198 198,.add 232 198 198,.const 233 1,.add 231 202 15]
def nextOps : List Op := [.add 231 213 15]
def program : Cmd := (linear beginOps).seq ((loop false).seq ((linear nextOps).seq (loop true)))
def cost (pc N n t q : ℕ) := ((t+q)*units n+280)*charge (pc+program.size) N

private theorem begin_mem (m : M) (z : m 15=0) : let v:=micro beginOps m
    v 230=2*m 198 ∧ v 232=2*m 198 ∧ v 233=1 ∧ v 231=m 202 ∧ (∀ i, i < 230 ∨ 233 < i → v i=m i) := by
  simp only [micro, beginOps, List.foldl_cons, exec_add, ne_eq, Nat.reduceEqDiff, not_false_eq_true, Function.update_of_ne, exec_const, z, add_zero, List.foldl_nil, Function.update_self, two_mul, Nat.add_left_cancel_iff, Nat.succ_ne_self, Function.update_apply, true_and];grind
private theorem next_mem (m : M) (z : m 15=0) : let v:=micro nextOps m
    v 231=m 213 ∧ (∀ i, i≠231 → v i=m i) := by simp only [micro, nextOps, List.foldl_cons, exec_add, z, add_zero, List.foldl_nil, Function.update_self, ne_eq, Function.update_apply, ite_eq_right_iff, true_and]; grind



theorem run (pc N n k r s t q af ar : ℕ) (m : M) (H : 4096 ≤ N) (hg : G N m) (z : m 15=0)
    (hs : m 198=s) (ht : m 202=t) (hq : m 213=q) (hk : m 211=k) (hr : m 214=r)
    (asf : m 145=af) (asr : m 133=ar) (cnf : m 146=(Words.table k).length) (cnr : m 134=(Words.table r).length)
    (loF : 4096 ≤ af) (loR : 4096 ≤ ar) (srcF : af+(Words.table k).length ≤ s) (srcR : ar+(Words.table r).length ≤ s)
    (dataF : Span m af (Words.table k)) (dataR : Span m ar (Words.table r))
    (slotF : 9*k*(Words.table k).length ≤ 2*s) (slotR : 9*r*(Words.table r).length ≤ 2*s)
    (widthF : k ≤ (n+2).size) (widthR : r ≤ (n+2).size) (hN : (2*(t+q)+2)*s ≤ N) :
    ∃ w, G N w ∧ Frame m w (2*s) ((2*(t+q)+2)*s) ∧
      (∀ j < t, Span w ((2*j+2)*s) (localRows r).flatten) ∧
      (∀ j < q, Span w ((2*(t+j)+2)*s) (localRows k).flatten) ∧ Runs program pc m w (cost pc N n t q) := by
  let cap:=pc+program.size
  let pcR:=pc+(linear beginOps).size
  let pcA:=pcR+(loop false).size
  let pcF:=pcA+(linear nextOps).size
  have p_end : pcF+(loop true).size=cap := by simp only [Nat.add_assoc, linear_size, program, Cmd.size, Nat.add_left_cancel_iff, pcF, pcR, cap, pcA]
  have pr_hi : pcR+(loop false).size ≤ cap := by change pcA ≤ cap;dsimp [pcF] at p_end;(clear * - p_end; omega)
  have pf_hi : pcF+(loop true).size ≤ cap := p_end.le
  have maxH : 2*s+t*(2*s)+q*(2*s) ≤ N := by convert hN using 1 <;> ring
  have lo : 4096 ≤ s := by (clear * - hs cnf loF srcF; omega)
  let u:=micro beginOps m
  obtain ⟨u230,u232,u233,u231,uf⟩ := begin_mem m z
  change u 230=_ at u230;change u 232=_ at u232;change u 231=_ at u231;change u 233=_ at u233
  have uf' (i : ℕ) (hi : i < 230 ∨ 233 < i) : u i=m i := uf _ hi
  have gu : G N u := by
    intro i; by_cases h : i=230 ∨ i=231 ∨ i=232 ∨ i=233
    · rcases h with h|h|h|h <;> subst i
      · rw [u230,hs];(clear * - maxH; omega)
      · rw [u231];exact hg _
      · rw [u232,hs];(clear * - maxH; omega)
      · rw [u233];(clear * - H; omega)
    · rw [uf' _ (by (clear * - h; omega))];exact hg _
  have huRun : Runs (linear beginOps) pc m u (160*charge cap N) := by
    have hb : ∀ p ∈ beginOps, ∀ v ∈ TriangleRelocate.literals p, v≤4096 := by decide
    exact (linear_runs beginOps pc m).weaken (TriangleRelocate.caller_cost _ cap _ _ hg (by decide) (fun p hp x hx => (hb _ hp _ hx).trans H))
  have su := span_ext dataR (m':=u) (fun i hi _ => (uf' i (Or.inr (by (clear * - loR hi; omega)))).symm)
  obtain ⟨v,gv,vf,pR,v230,v232,v233,runR⟩ := run_loop false pcR cap N n r ar (2*s) pr_hi H loR slotR widthR t (2*s) u gu
    ((uf' _ (Or.inl (by decide))).trans z) u233 ((uf' _ (Or.inl (by decide))).trans asr) ((uf' _ (Or.inl (by decide))).trans cnr)
    ((uf' _ (Or.inl (by decide))).trans hr) (u230.trans (congrArg (2*·) hs)) (u232.trans (congrArg (2*·) hs)) (u231.trans ht) (by (clear * - cnr loR srcR; omega)) (by (clear * - maxH; omega)) su
  have vu (i : ℕ) (cl : clean i) (lt : i < 2*s) : v i=m i := (vf i cl (Or.inl lt)).trans (uf' _ cl.2.1)
  let x:=micro nextOps v
  have vz : v 15=0 := (vu _ (by simp only [clean, Nat.reduceLT, or_false, Nat.reduceLeDiff, and_self]) (by (clear * - lo; omega))).trans z
  obtain ⟨x231,xf⟩ := next_mem v vz
  change x 231=_ at x231
  have xf' (i : ℕ) (hi : i≠231) : x i=v i := xf _ hi
  have gx : G N x := by intro i;by_cases h : i=231;subst i;rw [x231];exact gv _;rw [xf' _ h]; exact gv _
  have xm (i : ℕ) (cl : clean i) (lt : i < 2*s) : x i=m i := (xf' _ (by rcases cl.2.1 with h|h <;> (clear * - h; omega))).trans (vu _ cl lt)
  have hxRun : Runs (linear nextOps) pcA v x (40*charge cap N) := by
    have hb : ∀ p ∈ nextOps, ∀ val ∈ TriangleRelocate.literals p, val≤4096 := by decide
    exact (linear_runs nextOps pcA v).weaken (TriangleRelocate.caller_cost _ cap _ _ gv (by decide) (fun p hp val hv => (hb _ hp _ hv).trans H))
  have sx := span_ext dataF (m':=x) (fun i hi hj => (xm i (by unfold clean;(clear * - loF hi; omega)) (by (clear * - loF srcF hi hj; omega))).symm)
  obtain ⟨w,gw,wf,pF,_,_,_,runF⟩ := run_loop true pcF cap N n k af (2*s) pf_hi H loF slotF widthF q (2*s+t*(2*s)) x gx
    ((xf' _ (by decide)).trans vz) ((xf' _ (by decide)).trans v233) ((xm _ (by simp only [clean, sr, ↓reduceIte, Nat.reduceLT, or_false, Nat.reduceLeDiff, and_self]) (by change 145 < _;(clear * - lo; omega))).trans asf)
    ((xm _ (by simp only [clean, cr, ↓reduceIte, Nat.reduceLT, or_false, Nat.reduceLeDiff, and_self]) (by change 146 < _;(clear * - lo; omega))).trans cnf) ((xm _ (by simp only [clean, kr, ↓reduceIte, Nat.reduceLT, or_true, or_false, Nat.reduceLeDiff, and_self]) (by change 211 < _;(clear * - lo; omega))).trans hk)
    ((xf' _ (by decide)).trans v230) ((xf' _ (by decide)).trans v232) (x231.trans ((vu _ (by simp only [clean, Nat.reduceLT, or_true, or_false, Nat.reduceLeDiff, and_self]) (by (clear * - lo; omega))).trans hq)) (by (clear * - srcF v230; omega)) maxH sx
  have eend : (2*(t+q)+2)*s=2*s+t*(2*s)+q*(2*s) := by ring
  refine ⟨w,gw,?_,?_,?_,?_⟩
  · intro i cl io;rw [eend] at io
    exact (wf _ cl (by omega)).trans ((xf' _ (by rcases cl.2.1 with h|h <;> (clear * - h; omega))).trans ((vf _ cl (by omega)).trans (uf' _ cl.2.1)))
  · intro j hj
    rw [show (2*j+2)*s=2*s+j*(2*s) by ring];apply span_ext (pR j hj)
    intro i hlo hhi;rw [TriangleRelocate.caller_length] at hhi
    have lt : (j+1)*(2*s) ≤ t*(2*s) := Nat.mul_le_mul_right _ hj
    rw [Nat.succ_mul] at lt
    exact ((wf _ (by unfold clean;(clear * - slotR lo hlo hhi; omega)) (Or.inl (by (clear * - slotR v230 hhi lt; omega)))).trans (xf' _ (by (clear * - slotR lo hlo hhi; omega)))).symm
  · intro j hj;rw [show (2*(t+j)+2)*s=2*s+t*(2*s)+j*(2*s) by ring];exact pF j hj
  · have runF' := seq_runs hxRun runF
    have run := seq_runs huRun (seq_runs runR runF')
    apply run.weaken
    change 160*charge cap N+((t*units n+40)*charge cap N+(40*charge cap N+(q*units n+40)*charge cap N)) ≤ ((t+q)*units n+280)*charge cap N
    exact le_of_eq (by ring)
end TriangleTransfer
namespace TriangleTransfer
open TriangleRAM TriangleEmit TriangleIntegration TriangleCover
private theorem holds_span {m : M} {a : ℕ} {xs : List ℕ} (hx : TrianglePrep.Holds m a xs) : Span m a xs := by
  induction xs generalizing a with
  | nil => trivial
  | cons x xs ih => exact ⟨(TrianglePrep.holds_cons.mp hx).1,ih (TrianglePrep.holds_cons.mp hx).2⟩

private theorem repl (w : M) (s : ℕ) (b : Blob) (j i : ℕ)
    (h : ∀ l < j, Span w ((2*(i+l)+2)*s) b.rows.flatten) :
    ∀ L ∈ allocate s i (List.replicate j b), Span w L.atAddr L.table.flatten := by
  induction j generalizing i with
  | zero => simp only [List.replicate_zero, allocate, List.not_mem_nil, IsEmpty.forall_iff, implies_true]
  | succ j ih =>
    rw [List.replicate_succ]
    intro L hL;rcases List.mem_cons.mp hL with rfl|hL
    · simpa using h 0 (by omega)
    · apply ih (i+1) _ L hL;intro l hl
      simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h (l+1) (by (clear * - hl; omega))

private theorem slot (n k len low : ℕ) (hk : k ≤ (n+2).size) (hl : len ≤ low) : 9*k*len ≤ 2*roomy n low := by
  have hsz : (n+2).size ≤ n+2 := Nat.size_le.mpr Nat.lt_two_pow_self
  have hx : n+2 ≤ 2^(n+1) := Nat.lt_two_pow_self
  have hp : 2^(n+1+4) ≤ 2^(16*n+16) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_add] at hp;norm_num at hp
  have h9 : 9*k ≤ 2^(16*n+16) := by omega
  have hh := Nat.mul_le_mul hl h9
  unfold roomy;linarith only [hh, Nat.zero_le (2^(16*n+16)), Nat.zero_le (low*2^(16*n+16))]

theorem place (pc N n : ℕ) (m : M) (hg : G N m) (z : m 15=0)
    (hk : m 211=(n+2).size) (hq : m 213=n/(n+2).size) (hr : m 214=n%(n+2).size)
    (ht : m 202=(if m 214=0 then 0 else 1)) (hs : m 198=roomy n (m 130))
    (tables : TriangleLocal.Pair.Tables m (m 211) (m 214) 4096)
    (hN : (2*(blobs n).length+4)*(m 198) ≤ N) :
    ∃ w, G N w ∧ (∀ i, clean i → i < 2*m 198 → w i=m i) ∧
      (∀ L ∈ allocate (m 198) 0 (blobs n), Span w L.atAddr L.table.flatten) ∧
      Runs program pc m w (cost pc N n (m 202) (m 213)) := by
  have hsPos : m 130 < m 198 := by rw [hs];unfold roomy;have := Nat.le_mul_of_pos_right (m 130+1) (Nat.two_pow_pos (16*n+16));(clear * - this; omega)
  have sep := tables.separate;have base := tables.firstBase;have endSrc := tables.free
  have low : 4096 ≤ m 130 := by (clear * - sep base endSrc; omega)
  have bshape := TriangleDimensions.blobs_of_regs n m hk hq hr
  have hlen : (blobs n).length=m 202+m 213 := by rw [bshape,ht];split <;> simp <;> (clear * - ; omega)
  have hSize : (2*(m 202+m 213)+2)*m 198 ≤ N := (Nat.mul_le_mul_right _ (by (clear * - hq ht hlen; omega))).trans hN
  have H : 4096 ≤ N := by have hx := Nat.mul_le_mul_right (m 198) (show 1≤2*(m 202+m 213)+2 by (clear * - hq ht hlen; omega));rw [one_mul] at hx;(clear * - hs hsPos endSrc low hSize hx; omega)
  have hkpos : 0 < (n+2).size := Nat.size_pos.mpr (by (clear * - ; omega))
  have leR : m 214 ≤ (n+2).size := hr ▸ (Nat.mod_lt n hkpos).le
  obtain ⟨w,gw,wf,outR,outF,runP⟩ := run pc N n (m 211) (m 214) (m 198) (m 202) (m 213) (m 145) (m 133) m H hg z rfl rfl rfl rfl rfl rfl rfl tables.firstCount tables.secondCount base (by (clear * - sep base; omega)) (by (clear * - hs hsPos sep endSrc; omega)) (by (clear * - hs hsPos endSrc; omega)) (holds_span tables.firstWords) (holds_span tables.secondWords)
    (hs.symm ▸ slot n _ _ _ hk.le (by (clear * - sep base endSrc; omega))) (hs.symm ▸ slot n _ _ _ leR (by (clear * - sep base endSrc; omega))) hk.le leR hSize
  refine ⟨w,gw,fun i cl lt => wf i cl (Or.inl lt),?_,runP⟩
  rw [bshape];split <;> rename_i h
  · have hz : m 202=0 := by simpa only [h,if_true] using ht
    apply repl; intro l hl;simpa [hz] using outF l hl
  · have ho : m 202=1 := by simpa only [h,if_false] using ht
    intro L hL;rcases List.mem_cons.mp hL with rfl|hL
    · exact outR 0 (by (clear * - ht ho; omega))
    · apply repl _ _ _ _ (0+1) _ L hL;intro l hl;simpa [ho] using outF l hl

end TriangleTransfer
namespace TriangleTransfer
open TriangleRAM TriangleEmit TriangleIntegration TriangleCover MinrankTW
private theorem charge_bits (pc N e : ℕ) (hN : N ≤ 2^e) : charge pc N ≤ 10*(pc+e+70) := by
  have ge : 1 ≤ 2^e := Nat.one_le_two_pow
  have h₁ : pc+64 ≤ (pc+64)*2^e := Nat.le_mul_of_pos_right _ ge
  have h₂ := Nat.mul_le_mul_right (2^e) (Nat.lt_two_pow_self (n:=pc+66)).le
  have h₃ : pc+2*N+64 < 2^(pc+67+e) := by
    rw [pow_add,Nat.add_succ,pow_succ]
    rw [Nat.add_mul pc 66, Nat.add_mul pc 64] at *
    have : 0<2^(pc+66)*2^e := Nat.mul_pos (by positivity) (by positivity)
    linarith only [h₁,h₂,hN,this]
  have hs := Nat.size_le.mpr h₃
  unfold charge logLen;omega

theorem cost_polynomial (pc K d : ℕ) : ∃ C : ℕ, ∀ n N t q, t ≤ 1 → q ≤ n → N ≤ 2^(K*(n+1)^d) →
    cost pc N n t q ≤ C*(n+1)^(d+7) := by
  let A := 53680*4^6+400;let B := 10*(pc+program.size+K+70)
  refine ⟨(A+280)*B,?_⟩;intro n N t q ht hq hN
  let x := n+1
  have hx : 1 ≤ x := by dsimp [x];(clear * - ; omega)
  have hx6 : 1 ≤ x^6 := one_le_pow₀ hx
  have hx7 : 1 ≤ x^7 := one_le_pow₀ hx
  have hxd : 1 ≤ x^d := one_le_pow₀ hx
  have eu : units n = 53680*4^6*x^6+400 := by unfold units;change 53680*(4*x)^6+400 = _;ring
  have ha : units n ≤ A*x^6 := by rw [eu];change _ ≤ (53680*4^6+400)*x^6;rw [Nat.add_mul];(clear * - hx6; omega)
  have hb' : charge (pc+program.size) N ≤ 10*(pc+program.size+K*x^d+70) := charge_bits _ _ _ hN
  have hb : charge (pc+program.size) N ≤ B*x^d := hb'.trans (by
    dsimp only [B]; have := Nat.mul_le_mul_left (pc+program.size+70) hxd
    rw [Nat.mul_one] at this
    linarith only [this])
  have hl : t+q ≤ x := by dsimp [x];(clear * - ht hq; omega)
  have hpre := Nat.mul_le_mul hl ha
  have hpre' : (t+q)*units n+280 ≤ (A+280)*x^7 := by linarith only [hpre,hx7]
  apply (Nat.mul_le_mul hpre' hb).trans
  change _ ≤ (A+280)*B*x^(d+7);rw [pow_add];exact le_of_eq (by ring)
end TriangleTransfer
namespace TriangleMeta

theorem after_ready {N} (k : ℕ) (r : Rg) (H : ready k r N) : rb (endPhase k r) N := by
  induction k generalizing r with
  | zero => exact H.1
  | succ k ih =>
    obtain ⟨hr,hp,hptr,hw,hl,hd,hc,hpos,h1,hk⟩ := H
    rw [Nat.succ_mul] at hw hl hd
    have hx : (r 7*r 4)*r 7^k = r 4*r 7^(k+1) := by rw [pow_succ]; ring
    have hprod : (r 7*r 4)*r 7^k ≤ N := hx ▸ hc
    have hcurr := (Nat.le_mul_of_pos_right (r 7*r 4) (pow_pos hpos k)).trans hprod
    have hs : layerSafe r N := ⟨hr,hp,by (clear * - hptr hk; omega),hcurr,h1⟩
    obtain ⟨_,e1,_,e3,e4,e5,e6,e7,e8,e9,e10,e11⟩ := next_fields r h1
    apply ih (next r)
    unfold ready; rw [e1,e3,e4,e5,e6,e7,e8,e9,e10,e11]
    exact ⟨next_rb _ hs (by (clear * - hw e3; omega)) (by (clear * - hl e5; omega)) (by (clear * - hd e8; omega)),by (clear * - hp e1; omega),by (clear * - hptr hk e1; omega),by (clear * - hw e3; omega),by (clear * - hl e5; omega),by (clear * - hd e8; omega),hprod,hpos,rfl,by (clear * - hk; omega)⟩
end TriangleMeta

namespace TriangleBound
open TriangleRAM TriangleEmit TriangleMeta

private def widths (shape : List (ℕ×ℕ)) := (shape.map Prod.fst).sum
private def counts (shape : List (ℕ×ℕ)) := (shape.map Prod.snd).prod

private theorem descriptors_bound (shape : List (ℕ×ℕ)) (s i p w c N : ℕ)
    (hs : 203 ≤ s) (hp : p ≤ N) (hptr : (2*(i+shape.length)+4)*s ≤ N)
    (hw : w+widths shape ≤ N) (hc : c*counts shape ≤ N) (ht : 1+(w+widths shape)*(c*counts shape) ≤ N)
    (hok : ∀ z ∈ shape, 0 < z.2 ∧ z.1 ≤ N ∧ z.2 ≤ N) :
    ∀ x ∈ descriptors s i p w c shape, x ≤ N := by
  induction shape generalizing i p w c with
  | nil => simpa [descriptors,widths,counts] using (show ∀ x, x=c ∨ x=1+w*c → x≤N by simp only [counts, List.map_nil, List.prod_nil, mul_one, widths, List.sum_nil, add_zero] at hc ht;intros x hx;rcases hx with rfl|rfl <;> assumption)
  | cons z zs ih =>
    obtain ⟨u,v⟩ := z
    have hh := hok (u,v) List.mem_cons_self
    have htail : ∀ y∈zs, 0<y.2 ∧ y.1≤N ∧ y.2≤N := fun y hy=>hok y (List.mem_cons_of_mem _ hy)
    have count_pos : 0 < counts zs := List.prod_pos (by intro x hx; obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx; exact (htail z hz).1)
    change w+(u+widths zs)≤N at hw
    change c*(v*counts zs)≤N at hc
    change 1+(w+(u+widths zs))*(c*(v*counts zs))≤N at ht
    have hi : (2*i+3)*s ≤ N := (Nat.mul_le_mul_right _ (by simp only [List.length_cons];(clear * - ; omega) : 2*i+3 ≤ 2*(i+((u,v)::zs).length)+4)).trans hptr
    have hp' : (2*i+2)*s ≤ N := (Nat.mul_le_mul_right _ (by (clear * - ; omega) : 2*i+2 ≤ 2*i+3)).trans hi
    have h17 : 17 ≤ N := by have h := Nat.le_mul_of_pos_left s (by (clear * - ; omega) : 0<2*i+3);(clear * - hs hi h; omega)
    have d_ok : (if zs.isEmpty then 17 else (2*i+3)*s)≤N := by split <;> assumption
    have cc : c ≤ N := (Nat.le_mul_of_pos_right c (Nat.mul_pos hh.1 count_pos)).trans hc
    have hr := ih (i+1) (if zs.isEmpty then 17 else (2*i+3)*s) (u+w) (v*c) d_ok (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hptr)
      (by (clear * - hw; omega)) (by simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hc) (by simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using ht) htail
    intro x hx
    simp only [descriptors,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with (rfl|rfl|rfl|rfl|rfl|rfl|rfl)|hrx
    · exact hp'
    · exact hh.2.1
    · exact hh.2.2
    · exact hp
    · (clear * - hw; omega)
    · exact cc
    · exact d_ok
    · exact hr _ hrx

private theorem descriptors_length (shape : List (ℕ×ℕ)) (s i p w c : ℕ) :
    (descriptors s i p w c shape).length=7*shape.length+2 := by
  induction shape generalizing i p w c with
  | nil => rfl
  | cons z zs ih => cases z; simp only [descriptors, List.isEmpty_iff, List.cons_append, List.nil_append, List.length_cons, ih, Nat.add_right_cancel_iff];omega



theorem run_sized (bs : List Blob) (m : TriangleRAM.Mem) (s t q N : ℕ)
    (hs : 203 ≤ s) (hs' : stride bs ≤ s) (hlim : (2*bs.length+4)*s ≤ N)
    (hg : Good m N) (z : m 15=0) (h198 : m 198=s) (h199 : m 199=t+q) (h202 : m 202=t)
    (hposA : 0 < m 201) (hposB : 0 < m 197)
    (hshape : sizes bs = List.replicate t (m 200,m 201) ++ List.replicate q (m 196,m 197)) :
    ∃ v, TriangleMeta.Sim call m v (14+descriptorTicks t q (m 201) (m 197) (blobsWidth bs)) N ∧
      v 0=s ∧ v 1=bs.length ∧ Span v s (descriptors s 0 17 0 1 (sizes bs)) ∧ Good v N ∧
      ∀ L∈allocate s 0 bs, Span m L.atAddr L.table.flatten → Span v L.atAddr L.table.flatten := by
  have hlen : bs.length = t+q := by simpa [sizes] using congrArg List.length hshape
  have hwidth : blobsWidth bs = t*m 200 + q*m 196 := by
    simpa [widths,blobsWidth,sizes,List.map_map,Function.comp_def, nsmul_eq_mul] using congrArg widths hshape
  have hcard : cardinality bs = (m 201)^t * (m 197)^q := by
    simpa [counts,cardinality,sizes,List.map_map,Function.comp_def] using congrArg counts hshape
  have hpos : 0 < cardinality bs := hcard ▸ Nat.mul_pos (pow_pos hposA _) (pow_pos hposB _)
  have allSize : 40+8*bs.length+((blobsWidth bs)*(cardinality bs)+(cardinality bs)+(blobsWidth bs)+1) ≤ s := by
    simpa only [stride,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.add_assoc] using hs'
  have hW : blobsWidth bs ≤ s := by (clear * - h198 h199 h202 hlen hwidth hcard hpos allSize; omega)
  have hC : cardinality bs ≤ s := by (clear * - h198 h199 h202 hlen hwidth hcard allSize; omega)
  have hWC : 1+blobsWidth bs * cardinality bs ≤ s := by (clear * - h198 h199 h202 hlen hwidth hcard hpos allSize; omega)
  have hstream : 7*bs.length+2 ≤ s := by (clear * - h198 hwidth hcard hpos allSize hWC; omega)
  have h4 : 4*s ≤ N := (Nat.mul_le_mul_right _ (by (clear * - h199 h202 hlen; omega) : 4≤2*bs.length+4)).trans hlim
  have h3 : 3*s ≤ N := by (clear * - hs h198 h4; omega)
  have haCount : (m 201)^t ≤ cardinality bs := hcard ▸ Nat.le_mul_of_pos_right _ (pow_pos hposB q)
  let a := loaded m
  let b := switchR (endPhase t a) (m 196) (m 197)
  let f := endPhase q b
  have hz0 : a 0=t+q := h199
  have hz1 : a 1=s := h198
  have hz3 : a 3=0 := rfl
  have hz4 : a 4=1 := rfl
  have hz5 : a 5=2*s := by change m 198 + m 198 = 2*s;(clear * - h198; omega)
  have hz6 : a 6=m 200 := rfl
  have hz7 : a 7=m 201 := rfl
  have hz8 : a 8=3*s := by change m 198 + m 198 + m 198 = 3*s;(clear * - h198; omega)
  have hz9 : a 9=2*s := hz5
  have hz10 : a 10=t := h202
  have hz11 : a 11=1 := rfl
  have rbA : rb a N := by
    intro i;fin_cases i <;> first | exact hg _ | exact (show 17 ≤ N by (clear * - hs h198 h3 hz1; omega)) | exact (show 0 ≤ N by (clear * - ; omega)) | exact (show 1 ≤ N by (clear * - hs h198 h4 hz1; omega)) | change m 198 + m 198 ≤ N;(clear * - hs h198 h3 hz1; omega) | change m 198 + m 198 + m 198 ≤ N;(clear * - h198 h3 hz1; omega)
  have maxP : 3*s + (t+q)*(2*s) ≤ N := by rw [← hlen];linarith only [hlim,Nat.zero_le s]
  have pT := Nat.mul_le_mul_right (2*s) (show t≤t+q by (clear * - h202 hlen hz0 hz10; omega))
  have rdA : ready t a N := by
    unfold ready;rw [hz1,hz3,hz4,hz5,hz6,hz7,hz8,hz9,hz11,hz10];simp only [Nat.zero_add,Nat.one_mul]
    exact ⟨rbA,by (clear * - hs h198 hz1; omega),by omega,by omega,by (clear * - h198 hz1 hz9 maxP pT; omega),by (clear * - h198 hz1 maxP pT; omega),by omega,hposA,by trivial,by trivial⟩
  obtain ⟨a0,a1,a3,a4,a5,a6,a7,a8,a9,a10,a11⟩:=end_fields t a hz11
  have arb := after_ready t a rdA
  have rbB : rb b N := by
    intro i
    by_cases h6 : i=6 <;> by_cases h7 : i=7 <;> by_cases h10 : i=10 <;> simp [b,switchR,Function.update_apply,h6,h7,h10] <;> first | exact hg _ | exact arb _
  have hpp : 3*s+t*(2*s)+q*(2*s) ≤ N := by simpa only [Nat.add_mul,Nat.add_assoc] using maxP
  have rdB : ready q b N := by
    unfold ready;dsimp only [b];simp only [switchR,Function.update_of_ne,Function.update_self,ne_eq,Fin.reduceFinMk,Fin.isValue,reduceCtorEq] at *
    refine ⟨rbB,?_,?_,?_,?_,?_,?_,hposB,?_,?_⟩
    all_goals simp (config:={decide:=true}) only [Function.update_apply,↓reduceIte,a0,a1,a3,a4,a5,a6,a7,a8,a9,a10,a11,hz0,hz1,hz3,hz4,hz5,hz6,hz7,hz8,hz9,hz10,hz11,Nat.zero_add,Nat.one_mul] <;> omega
  have b3 : b 3=t*m 200 := by simp only [switchR, Fin.isValue, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, a3, hz3, hz6, zero_add, b]
  have b4 : b 4=(m 201)^t := by simp only [switchR, Fin.isValue, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, a4, hz4, hz7, one_mul, b]
  have b1 : b 1=s+7*t := by simp only [switchR, Fin.isValue, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, a1, hz1, Nat.add_left_cancel_iff, b]
  have b6 : b 6=m 196 := by simp only [switchR, Fin.isValue, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_self, b]
  have b7 : b 7=m 197 := by simp only [switchR, Fin.isValue, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_self, b]
  have b11 : b 11=1 := by simp only [switchR, Fin.isValue, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, a11, b]
  obtain ⟨_,f1,f3,f4,_,_,_,_,_,_,f11⟩:=end_fields q b b11
  change f 1 = _ at f1;change f 3 = _ at f3;change f 4 = _ at f4;change f 11=1 at f11
  rw [b3,b6,←hwidth] at f3
  rw [b4,b7,←hcard] at f4
  have ft : trailerSafe f N := ⟨after_ready q b rdB,by omega,by omega,by rw [f3,f4];omega,f11⟩
  obtain ⟨v,vr,v0,v1,vd,vg,vf⟩ := run_call m s t q N h198 h199 h202 hs h3 hg z rdA rdB ft
  change TriangleMeta.Sim call m v (14+descriptorTicks t q (m 201) (m 197) (f 3)) N at vr
  rw [f3] at vr
  rw [←hshape] at vd vg vf
  have hgdesc := descriptors_bound (sizes bs) s 0 17 0 1 N hs (by omega) (by simpa [sizes] using hlim)
    (by simpa [widths,sizes,blobsWidth,Function.comp_def,List.map_map] using hW.trans (by omega : s≤N))
    (by simpa [counts,sizes,cardinality,Function.comp_def,List.map_map] using hC.trans (by omega : s≤N))
    (by simpa [widths,counts,sizes,blobsWidth,cardinality,List.map_map,Function.comp_def] using hWC.trans (by omega : s≤N)) (by
      intro y hy;rw [hshape] at hy;simp only [List.mem_append,List.mem_replicate] at hy;rcases hy with ⟨_,rfl⟩|⟨_,rfl⟩ <;> exact ⟨by assumption,hg _,hg _⟩)
  refine ⟨v,vr,v0,v1.trans hlen.symm,vd,vg hgdesc,?_⟩
  intro L hL hms
  apply span_ext hms;intro i hi hi'
  have hl := allocated_lower s 0 bs L hL
  simp only [Nat.mul_zero,Nat.zero_add] at hl
  have hl' := descriptors_length (sizes bs) s 0 17 0 1
  rw [show (sizes bs).length=bs.length by simp only [sizes, List.length_map]] at hl'
  exact (vf i (by omega) (by omega) (Or.inr (by omega)) (Or.inr (by omega))).symm

end TriangleBound
namespace TriangleIntegration
def publicBlobUniform (n : ℕ) := fun (b : TriangleEmit.Blob) (hb : b ∈ blobs n) => blob_uniform b hb
def publicShape (n : ℕ) := shape n
theorem publicStrideResult (n s : ℕ) : TriangleEmit.result [[]] (TriangleEmit.allocate s 0 (blobs n)) = TriangleEmit.result [[]] (layers n) := by
  rw [result_fold,result_fold,layers,allocate_tables,allocate_tables]
end TriangleIntegration

namespace TriangleFinish
open TriangleRAM TriangleCover TriangleIntegration TriangleEmit FasterExactColoring.ThreeColor FasterExactColoring.ThreeColor.Supplement


def Init (init : Cmd) (K d : ℕ) := ∀ n, ∃ (m : TriangleRAM.Mem) (s N : ℕ),
  Runs init 0 (initialMemory [n]) m (K*(n+1)^d*((fixedWidthFamily n).length+1)) ∧
  stride (blobs n) ≤ s ∧ (2*(blobs n).length+4)*s ≤ N ∧ N ≤ 2^(K*(n+1)^d) ∧
  Good m N ∧ m 0=s ∧ m 1=(blobs n).length ∧
  Span m s (TriangleMeta.descriptors s 0 17 0 1 (sizes (blobs n))) ∧
  ∀ L ∈ allocate s 0 (blobs n), Span m L.atAddr L.table.flatten

theorem dims (n : ℕ) : (blobs n).length ≤ n ∧ blobsWidth (blobs n) = 9*n ∧ cardinality (blobs n)=(fixedWidthFamily n).length := by
  obtain ⟨hc,hw,_⟩ := publicShape n
  refine ⟨by simpa [layers] using hc, by simpa [layers] using hw, ?_⟩
  have hd : (result [[]] (layers n)).length=cardinality (blobs n) := by simp only [layers, allocated_rows, List.length_cons, List.length_nil, zero_add, one_mul]
  rw [←hd,decode_result,List.length_map]

theorem flex_output (n s : ℕ) : cardinality (blobs n) :: (result [[]] (allocate s 0 (blobs n))).flatten = triangleFamilyCode (fixedWidthFamily n) := by
  rw [publicStrideResult, ←output_result n]
  simp only [layers, allocated_rows, List.length_cons, List.length_nil, zero_add, one_mul]

theorem writer_budget (n pc K d s N : ℕ) (m : TriangleRAM.Mem)
    (hs : stride (blobs n) ≤ s) (hl : (2*(blobs n).length+4)*s ≤ N) (hb : N ≤ 2^(K*(n+1)^d))
    (hg : Good m N) (h0 : m 0=s) (h1 : m 1=(blobs n).length)
    (hdesc : Span m s (TriangleMeta.descriptors s 0 17 0 1 (sizes (blobs n))))
    (hdata : ∀ L ∈ allocate s 0 (blobs n), Span m L.atAddr L.table.flatten) :
    ∃ f, Runs preparedWriter pc m f (1100*(K+pc+preparedWriter.size+313)*(n+1)^(d+2)*((fixedWidthFamily n).length+1)) ∧
      ∀ q, output ⟨q,f⟩ = triangleFamilyCode (fixedWidthFamily n) := by
  obtain ⟨f,sim,hy⟩ := emit_from_flexible_metadata (blobs n) m hs hl (publicBlobUniform n) hg h0 h1 hdesc hdata
  refine ⟨f,(sim pc).weaken ?_,fun q => (hy q).trans (flex_output n s)⟩
  obtain ⟨b,w,c⟩ := dims n
  let F := (fixedWidthFamily n).length
  let C := K+pc+preparedWriter.size+313
  have pp : 1 ≤ (n+1)^d := Nat.one_le_pow _ _ (by (clear * - ; omega))
  have hmul := Nat.mul_le_mul_left (pc+preparedWriter.size+313) pp
  have hc : charge (pc+preparedWriter.size) N ≤ 10*C*(n+1)^d := calc
    _ ≤ _ := (flex_charge _ hb).2
    _ ≤ 10*C*(n+1)^d := by dsimp [C];linarith only [hmul]
  have ticks : 2+((blobs n).length+1)*(40+7*blobsWidth (blobs n))*(cardinality (blobs n)+1) ≤ 110*(n+1)^2*(F+1) := by
    rw [w,c]; change 2+((blobs n).length+1)*(40+7*(9*n))*(F+1) ≤ _
    have a : (blobs n).length+1 ≤ n+1 := by (clear * - b; omega)
    have h := Nat.mul_le_mul_right (F+1) (Nat.mul_le_mul a (show 40+7*(9*n) ≤ 100*(n+1) by (clear * - ; omega)))
    linarith only [h,Nat.zero_le n,Nat.zero_le F,Nat.zero_le (n*F),Nat.zero_le (n^2),Nat.zero_le (n^2*F)]
  have bound := Nat.mul_le_mul ticks hc
  refine bound.trans_eq ?_
  dsimp [C,F];rw [pow_add];ring

def Goal : Prop := sublinear coverEnvelope ∧ ∃ (A : Program) (C : ℝ) (d : ℕ), 0 < C ∧ deterministic A ∧
  ∀ n : ℕ, ∃ F : List (TwoLists n), F.Nodup ∧ (∀ L ∈ F, twoListsValid L) ∧
    (∀ f : TriangleVertex n → Fin 4, triangleColoring f → ∃ L ∈ F, compatible f L) ∧
    (F.length : ℝ) ≤ (9/2 : ℝ)^n * Real.exp (coverEnvelope n) ∧
    runWithin A [n] (C*(n+1 : ℕ)^d*(F.length+1 : ℕ)) (fun y => y = triangleFamilyCode F)

theorem finish (init : Cmd) (K d : ℕ) (hinit : Init init K d) : Goal := by
  let H := 1100*(K+init.size+preparedWriter.size+313)
  let s := Cmd.seq init preparedWriter
  refine ⟨envelope_sublinear,asProgram (s.code 0),((K+H+1020 : ℕ):ℝ),d+2,by positivity,deterministic_asProgram _,fun n => ?_⟩
  let F := fixedWidthFamily n
  obtain ⟨⟨hnod,hval,hcov⟩,hsize⟩ := fixedWidthFamily_spec n
  refine ⟨F,hnod,hval,hcov,hsize,?_⟩
  obtain ⟨m,S,N,hi,hs,hl,hb,hg,h0,h1,hdesc,hdata⟩ := hinit n
  obtain ⟨f,hw,hy⟩ := writer_budget n init.size K d S N m hs hl hb hg h0 h1 hdesc hdata
  have run : Runs s 0 (initialMemory [n]) f (K*(n+1)^d*(F.length+1)+H*(n+1)^(d+2)*(F.length+1)) := seq_runs hi (by simpa only [Nat.zero_add] using hw)
  apply runWithin_of_runs run _ (hy _)
  have hread := output_charge hnod hval ⟨s.size,f⟩ (hy _)
  have hx : 1 ≤ n+1 := by (clear * - ; omega)
  let G := (n+1)^(d+2)*(F.length+1)
  have ha (v : ℕ) (hv : v ≤ d+2) : (n+1)^v*(F.length+1) ≤ G :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hx hv)
  have hin : inputCost [n] ≤ 20*(n+1) := by
    have hz : n.size ≤ n := Nat.size_le.mpr n.lt_two_pow_self
    have h16 : (16 : ℕ).size=5 := rfl
    simp only [inputCost, MinrankTW.logLen, List.length_cons, List.length_nil, zero_add, Nat.size_one, Nat.reduceAdd, List.getD_eq_getElem?_getD, List.range_succ, List.range_zero, List.nil_append, List.map_cons, add_zero, h16, Order.lt_one_iff, getElem?_pos, List.getElem_cons_zero, Option.getD_some, List.map_nil, List.sum_cons, List.sum_nil, ge_iff_le]; (clear * - hz; omega)
  have hh : n+1 ≤ G := calc
    _ = (n+1)^1 := by simp only [pow_one, Nat.add_left_cancel_iff]
    _ ≤ (n+1)^1*(F.length+1) := by linarith only [Nat.zero_le ((n+1)*F.length)]
    _ ≤ _ := ha 1 (by (clear * - ; omega))
  have hIn := hin.trans (Nat.mul_le_mul_left 20 hh)
  have hEarly := Nat.mul_le_mul_left K (ha d (by (clear * - ; omega)))
  have hOut := Nat.mul_le_mul_left 1000 (ha 2 (by (clear * - ; omega)))
  change outputCost _ ≤ 1000*(n+1)^2*(F.length+1) at hread
  have total : inputCost [n] + (K*(n+1)^d*(F.length+1)+H*(n+1)^(d+2)*(F.length+1)) + outputCost ⟨s.size,f⟩ ≤ (K+H+1020)*(n+1)^(d+2)*(F.length+1) := by
    rw [Nat.mul_assoc (K+H+1020)];change _ ≤ (K+H+1020)*G
    have hE : H*((n+1)^(d+2)*(F.length+1)) = H*G := rfl
    linarith only [hIn,hEarly,hOut,hread,hE]
  exact_mod_cast total
end TriangleFinish

namespace TriangleFinish
open TriangleRAM TriangleCover TriangleIntegration TriangleEmit FasterExactColoring.ThreeColor


def flag (r : ℕ) := if r=0 then 0 else 1

theorem shape_sizes (n s : ℕ) (m : TriangleRAM.Mem)
    (hk : m 211=(n+2).size) (hq : m 213=n/(n+2).size) (hr : m 214=n%(n+2).size)
    (hw₁ : m 196=9*(m 211)) (hc₁ : m 197=(Words.table (m 211)).length)
    (hw₀ : m 200=9*(m 214)) (hc₀ : m 201=(Words.table (m 214)).length) :
    sizes (blobs n) = List.replicate (flag (m 214)) (m 200,m 201) ++ List.replicate (m 213) (m 196,m 197) := by
  have h := TriangleDimensions.blobs_of_regs n m hk hq hr
  by_cases hz : m 214=0 <;> simp [sizes,h,hz,flag,hw₀,hw₁,hc₀,hc₁,localRows]

theorem local_len_pos (k : ℕ) : 0 < (Words.table k).length := by
  open FasterExactColoring.ThreeColor.Supplement in
    let f : TriangleVertex k → Fin 4 := fun v => ⟨v.2.val+1,by have := v.2.isLt;omega⟩
    have hf : triangleColoring f := fun i => ⟨fun x y h => Fin.ext (by simpa [f] using congrArg Fin.val h),⟨2,rfl⟩⟩
    obtain ⟨L,hL,_⟩ := (blockFamily_spec k).2.2.1 f hf
    have := List.length_pos_of_mem hL
    change 0 < (Words.table k).length
    have eq := congrArg List.length (Words.table_correct k)
    simp only [List.length_map] at eq
    omega

def ShapeOK (n s t q : ℕ) (m : TriangleRAM.Mem) : Prop :=
  m 198=s ∧ m 199=t+q ∧ m 202=t ∧ 0 < m 201 ∧ 0 < m 197 ∧
  sizes (blobs n) = List.replicate t (m 200,m 201) ++ List.replicate q (m 196,m 197)

theorem shapeOK_of_regs (m : TriangleRAM.Mem) (n s : ℕ)
    (hk : m 211=(n+2).size) (hq : m 213=n/(n+2).size) (hr : m 214=n%(n+2).size)
    (h198 : m 198=s) (h199 : m 199=flag (m 214)+m 213) (h202 : m 202=flag (m 214))
    (hw₁ : m 196=9*(m 211)) (hc₁ : m 197=(Words.table (m 211)).length)
    (hw₀ : m 200=9*(m 214)) (hc₀ : m 201=(Words.table (m 214)).length) : ShapeOK n s (flag (m 214)) (m 213) m :=
  ⟨h198,h199,h202,hc₀ ▸ local_len_pos _,hc₁ ▸ local_len_pos _,shape_sizes n s m hk hq hr hw₁ hc₁ hw₀ hc₀⟩

private theorem card_sizes (bs : List Blob) : ((sizes bs).map Prod.snd).prod = cardinality bs := by simp only [sizes, List.map_map, Function.comp_def, cardinality]
private theorem rep_prod (t u : ℕ) : (List.replicate t u).prod = u^t := by induction t with | zero => rfl | succ t ih => simp only [List.replicate_succ, List.prod_cons, ih, pow_succ']



theorem descriptor_cost (n s t q : ℕ) (m : TriangleRAM.Mem) (shape : ShapeOK n s t q m) :
    14+TriangleMeta.descriptorTicks t q (m 201) (m 197) (blobsWidth (blobs n)) ≤
    120*(n+1)*((fixedWidthFamily n).length+1) := by
  obtain ⟨_,_,_,uf,vf,sz⟩ := shape
  have l := congrArg List.length sz
  simp only [sizes,List.length_map,List.length_append,List.length_replicate] at l
  obtain ⟨lb,w,card⟩ := dims n
  have comp := card_sizes (blobs n)
  rw [sz,List.map_append,List.map_replicate,List.map_replicate,List.prod_append,rep_prod,rep_prod,card] at comp
  let u := m 201; let v := m 197; let F := (fixedWidthFamily n).length
  change u^t*v^q=F at comp
  have used (a j : ℕ) (h : 0<a) : j=0 ∨ a ≤ a^j := by
    by_cases z : j=0; exact Or.inl z
    exact Or.inr (by simpa using Nat.pow_le_pow_right (n:=a) (by (clear * - h; omega)) (by (clear * - z; omega) : 1≤j))
  have hu : t*u ≤ t*F := by
    rcases used u t uf with e|h
    · simp [e]
    · exact Nat.mul_le_mul_left _ (h.trans ((Nat.le_mul_of_pos_right (u^t) (pow_pos vf q)).trans_eq comp))
  have hv : q*v ≤ q*F := by
    rcases used v q vf with e|h
    · simp [e]
    · exact Nat.mul_le_mul_left _ (h.trans ((Nat.le_mul_of_pos_left (v^q) (pow_pos uf t)).trans_eq comp))
  have htq : t+q ≤ n := l ▸ lb
  have h := Nat.mul_le_mul_right F htq
  unfold TriangleMeta.descriptorTicks; rw [w]; change 14+(t*(29+4*u)+1+(3+(q*(29+4*v)+1+(8+4*(9*n))))) ≤ 120*(n+1)*(F+1)
  linarith only [hu,hv,htq,h,Nat.zero_le t,Nat.zero_le q,Nat.zero_le F,Nat.zero_le n,Nat.zero_le (n*F)]



def Placed (pre : Cmd) (K d : ℕ) : Prop := ∀ n, ∃ (m : TriangleRAM.Mem) (s N t q : ℕ),
  Runs pre 0 (initialMemory [n]) m (K*(n+1)^d*((fixedWidthFamily n).length+1)) ∧
  N ≤ 2^(K*(n+1)^d) ∧ stride (blobs n) ≤ s ∧ 203 ≤ s ∧ (2*(blobs n).length+4)*s ≤ N ∧
  Good m N ∧ m 15=0 ∧ ShapeOK n s t q m ∧ ∀ L ∈ allocate s 0 (blobs n), Span m L.atAddr L.table.flatten



def DescriptorLaw : Prop := ∀ (n s N t q : ℕ) (m : TriangleRAM.Mem),
  stride (blobs n) ≤ s → 203 ≤ s → (2*(blobs n).length+4)*s ≤ N → Good m N → m 15=0 → ShapeOK n s t q m →
  (∀ L ∈ allocate s 0 (blobs n), Span m L.atAddr L.table.flatten) → ∃ w,
  TriangleMeta.Sim TriangleMeta.call m w (14+TriangleMeta.descriptorTicks t q (m 201) (m 197) (blobsWidth (blobs n))) N ∧
  Good w N ∧ w 0=s ∧ w 1=(blobs n).length ∧ Span w s (TriangleMeta.descriptors s 0 17 0 1 (sizes (blobs n))) ∧
  ∀ L ∈ allocate s 0 (blobs n), Span w L.atAddr L.table.flatten

theorem after_descriptor (pre : Cmd) (K d : ℕ) (prep : Placed pre K d) (desc : DescriptorLaw) :
    Init (.seq pre TriangleMeta.call) (K+1200*(K+pre.size+TriangleMeta.call.size+313)) (d+1) := by
  let H := 1200*(K+pre.size+TriangleMeta.call.size+313)
  intro n
  obtain ⟨m,s,N,t,q,hi,hn,hs,hp,hl,hg,hz,hregs,htab⟩ := prep n
  obtain ⟨w,sim,good,h0,h1,descr,tab⟩ := desc n s N t q m hs hp hl hg hz hregs htab
  have x : 1 ≤ (n+1)^d := one_le_pow₀ (by (clear * - ; omega))
  have ch : TriangleMeta.scale (pre.size+TriangleMeta.call.size) N ≤ 10*(K+pre.size+TriangleMeta.call.size+313)*(n+1)^d := calc
    _ ≤ _ := (flex_charge _ hn).1
    _ ≤ _ := by have z:=Nat.mul_le_mul_left (pre.size+TriangleMeta.call.size+313) x; linarith only [z]
  let F := (fixedWidthFamily n).length
  have run₂ : Runs TriangleMeta.call pre.size m w (H*(n+1)^(d+1)*(F+1)) := by
    apply (sim _).weaken
    apply (Nat.mul_le_mul (descriptor_cost n s t q m hregs) ch).trans_eq
    dsimp [H,F];rw [pow_succ];ring
  have pa : K*(n+1)^d ≤ (K+H)*(n+1)^(d+1) := Nat.mul_le_mul (by (clear * - ; omega)) (Nat.pow_le_pow_right (by (clear * - ; omega)) (by (clear * - ; omega)))
  have pp := (Nat.mul_le_mul_left K (Nat.pow_le_pow_right (n:=n+1) (by (clear * - ; omega)) (Nat.le_succ d)))
  refine ⟨w,s,N,?_,hs,hl,hn.trans (Nat.pow_le_pow_right (by decide) pa),good,h0,h1,descr,tab⟩
  apply (seq_runs hi (by simpa only [Nat.zero_add] using run₂)).weaken
  change K*(n+1)^d*(F+1)+H*(n+1)^(d+1)*(F+1) ≤ (K+H)*(n+1)^(d+1)*(F+1)
  rw [Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ pp) _

theorem close_from_placed (pre : Cmd) (K d : ℕ) (prep : Placed pre K d) (desc : DescriptorLaw) : Goal :=
  finish _ _ _ (after_descriptor pre K d prep desc)
end TriangleFinish
namespace TriangleFinish
open TriangleRAM TriangleCover TriangleIntegration TriangleEmit FasterExactColoring.ThreeColor



theorem concrete_descriptor_law : DescriptorLaw := by
  intro n s N t q m hs hp hl hg hz hshape htab
  obtain ⟨h198,h199,h202,ha,hb,sz⟩ := hshape
  obtain ⟨v,sim,h0,h1,hspan,good,frame⟩ := TriangleBound.run_sized (blobs n) m s t q N hp hs hl hg hz h198 h199 h202 ha hb sz
  exact ⟨v,sim,good,h0,h1,hspan,fun L hL => frame L hL (htab L hL)⟩



theorem from_concrete (pre : Cmd) (K d : ℕ) (hp : Placed pre K d) : Goal :=
  close_from_placed pre K d hp concrete_descriptor_law
end TriangleFinish

namespace TriangleFinish
open TriangleRAM TriangleCover TriangleIntegration TriangleEmit FasterExactColoring.ThreeColor

def makeLocalData : Cmd := Cmd.seq TriangleKnobs.earlyAndSetting TriangleTransfer.program



theorem make_placed : ∃ K d, Placed makeLocalData K d := by
  obtain ⟨A,D,warm⟩ := TriangleKnobs.warm_run
  let pc := 0+TriangleKnobs.earlyAndSetting.size
  obtain ⟨B,price⟩ := TriangleTransfer.cost_polynomial pc A D
  refine ⟨A+B,D+7,fun n=>?_⟩
  obtain ⟨m,s,N,W,hN,built⟩ := warm n
  let t := m 202; let q := m 213
  have hlen : (blobs n).length ≤ n := (dims n).1
  have hlim : (2*(blobs n).length+4)*s ≤ N := (Nat.mul_le_mul_right _ (by (clear * - hlen; omega))).trans W.room
  have hh : m 198=roomy n (m 130) := W.strideReg.trans W.strideFormula
  obtain ⟨w,bw,stable,data,place⟩ := TriangleTransfer.place pc N n m W.bounded W.zero W.width W.quot W.rem W.remBlocks hh W.tables (by simpa only [W.strideReg] using hlim)
  have kept (i : ℕ) (hi : i≤213) (clean : TriangleTransfer.clean i) : w i=m i :=
    stable i clean (by have h:=W.big; rw [W.strideReg];(clear * - hi h; omega))
  have k196 := kept 196 (by decide) (by unfold TriangleTransfer.clean;decide)
  have k197 := kept 197 (by decide) (by unfold TriangleTransfer.clean;decide)
  have k198 := kept 198 (by decide) (by unfold TriangleTransfer.clean;decide)
  have k199 := kept 199 (by decide) (by unfold TriangleTransfer.clean;decide)
  have k200 := kept 200 (by decide) (by unfold TriangleTransfer.clean;decide)
  have k201 := kept 201 (by decide) (by unfold TriangleTransfer.clean;decide)
  have k202 := kept 202 (by decide) (by unfold TriangleTransfer.clean;decide)
  have shapeM : ShapeOK n s (flag (m 214)) (m 213) m := shapeOK_of_regs m n s W.width W.quot W.rem W.strideReg W.total W.remBlocks W.fullWidth W.fullCount W.remWidth W.remCount
  have tel : t=flag (m 214) := W.remBlocks
  have shapeW : ShapeOK n s t q w := by
    rcases shapeM with ⟨u198,u199,u202,u201,u197,usz⟩
    refine ⟨k198.trans u198, k199.trans ?_, k202.trans ?_, by rwa [k201],by rwa [k197],?_⟩
    · rw [tel];exact u199
    · rw [tel];exact u202
    · rw [k200,k201,k196,k197,tel];exact usz
  have tc : t ≤ 1 := by change m 202 ≤ 1; rw [W.remBlocks]; exact TriangleKnobs.flag_le _
  have qc : q ≤ n := by change m 213 ≤ n; rw [W.quot]; exact Nat.div_le_self ..
  have charge := price n N t q tc qc hN
  have monotone : A*(n+1)^D ≤ A*(n+1)^(D+7) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by (clear * - ; omega)) (by (clear * - ; omega)))
  have numerical : A*(n+1)^D ≤ (A+B)*(n+1)^(D+7) := monotone.trans (Nat.mul_le_mul_right _ (by (clear * - ; omega)))
  refine ⟨w,s,N,t,q,?_,hN.trans (Nat.pow_le_pow_right (by decide) numerical),W.strideOk,by have := W.big;(clear * - this; omega),hlim,bw,(kept 15 (by decide) (by unfold TriangleTransfer.clean;decide)).trans W.zero,shapeW,by simpa only [W.strideReg] using data⟩
  apply (seq_runs built place).weaken
  have h := Nat.add_le_add monotone charge
  have eq : A*(n+1)^(D+7)+B*(n+1)^(D+7)=(A+B)*(n+1)^(D+7) := (Nat.add_mul ..).symm
  have ub := h.trans_eq eq
  exact ub.trans (Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _))

theorem closed : Goal := by
  obtain ⟨K,d,init⟩ := make_placed
  exact from_concrete makeLocalData K d init
end TriangleFinish
open FasterExactColoring.ThreeColor FasterExactColoring.ThreeColor.Supplement in
theorem solution :
  sublinear coverEnvelope ∧
  ∃ (A : Program) (C : ℝ) (d : ℕ), 0 < C ∧ deterministic A ∧
    ∀ n : ℕ, ∃ F : List (TwoLists n),
      F.Nodup ∧ (∀ L ∈ F, twoListsValid L) ∧
      (∀ f : TriangleVertex n → Fin 4, triangleColoring f → ∃ L ∈ F, compatible f L) ∧
      (F.length : ℝ) ≤ (9/2 : ℝ)^n * Real.exp (coverEnvelope n) ∧
      runWithin A [n] (C*(n+1 : ℕ)^d*(F.length+1 : ℕ))
        (fun y => y = triangleFamilyCode F) := TriangleFinish.closed
