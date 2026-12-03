-- Prove2me | Definitions.hex_d5.hex_64.Def_ExactPatternStream_StreamingImplementation
-- name    : ExactPatternStream_StreamingImplementation
-- status  : Definition
-- author  : @cecece
-- created : 2026-12-02T21:33:30.048153+00:00
-- url     : https://prove2.me/theorems/d564e228-3cc3-5262-9a7d-ab210e283d86
-- title:
--   Packed word-RAM implementation of the streaming pattern matcher
-- statement:
--   For a pattern $P$ of length $m$ and a text $T$ of length $n$ over an alphabet of size $\sigma$, this module defines the word-RAM program that constructs the pattern hierarchy and processes the text stream. The word width is $w=c_w\ell(n)$, where $c_w$ is a fixed multiplier and $\ell(n)=\max\{1,\lceil\log_2(n+1)\rceil\}$. Packed records store the hash seeds, counters and boundary data for successive hierarchy levels. The module defines how the short- and long-group routines read and update these records, how the pattern and text passes call those routines, and how a character is reported. Its machine-state predicates relate the stored bits to the corresponding groups and event traces of Algorithms 1 and 2. These definitions specify the program and its invariants for the proof of Lemma 9.2.
-- source:
--   Implementation definitions for Paweł Gawrychowski, Wojciech Janczewski, Ce Jin, and Jelani Nelson, An Improved Streaming Algorithm for Exact Pattern Matching, STOC 2027 submission 1330, §9 (Algorithms 1 and 2), Lemma 9.2, p. 29 (PDF p. 30). https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1330.pdf#page=30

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
import Mathlib.Combinatorics.Graph.Subgraph
import Mathlib.Combinatorics.Matroid.Minor.Order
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

namespace ExactPatternStream
end ExactPatternStream
namespace ExactPatternStream.AnnotationProof
end ExactPatternStream.AnnotationProof
namespace ExactPatternStream.CompletenessProof
end ExactPatternStream.CompletenessProof
namespace ExactPatternStream.CounterProof
end ExactPatternStream.CounterProof
namespace ExactPatternStream.Dispatch
end ExactPatternStream.Dispatch
namespace ExactPatternStream.GroupReader
end ExactPatternStream.GroupReader
namespace ExactPatternStream.HashProof
end ExactPatternStream.HashProof
namespace ExactPatternStream.ImplementationProof
end ExactPatternStream.ImplementationProof
namespace ExactPatternStream.ImplementationProof.PrimeSearch
end ExactPatternStream.ImplementationProof.PrimeSearch
namespace ExactPatternStream.ImplementationProof.SeedRow
end ExactPatternStream.ImplementationProof.SeedRow
namespace ExactPatternStream.ImplementationProof.TapeDraw
end ExactPatternStream.ImplementationProof.TapeDraw
namespace ExactPatternStream.MachineProof
end ExactPatternStream.MachineProof
namespace ExactPatternStream.MainProof
end ExactPatternStream.MainProof
namespace ExactPatternStream.OnlineReport
end ExactPatternStream.OnlineReport
namespace ExactPatternStream.OutputClock
end ExactPatternStream.OutputClock
namespace ExactPatternStream.PackedRAM
end ExactPatternStream.PackedRAM
namespace ExactPatternStream.ResidualProof
end ExactPatternStream.ResidualProof
namespace ExactPatternStream.SoundProof
end ExactPatternStream.SoundProof
namespace ExactPatternStream.WeightProof
end ExactPatternStream.WeightProof
/- Stage.Assembler -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

def Reach {w : ℕ} (Q : Program) (ω : ℕ → BitVec w) (a b : Config w) :=
  ∃ t, run Q ω a t = b

end ExactPatternStream.MachineProof
end

/- Stage.Registers -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

def WritesWithin (R : Finset ℕ) : Instr → Prop
  | .one i | .read i | .coin i | .load i _ | .add i _ _ | .sub i _ _ | .mul i _ _
  | .udiv i _ _ | .umod i _ _ | .band i _ _ | .bor i _ _ | .bxor i _ _
  | .shl i _ _ | .shr i _ _ => i ∈ R
  | .store _ _ => False
  | .bltz _ _ | .jmp _ | .write _ | .halt => True

end ExactPatternStream.MachineProof
end

/- Stage.PackedWord -/
section
namespace ExactPatternStream.PackedRAM
open DynBrooks MachineProof

def readBit {w : ℕ} (mem : ℕ → BitVec w) (base i : ℕ) : Bool :=
  (mem (base+i/w)).getLsbD (i%w)

def bitWord (w : ℕ) (v : Bool) : BitVec w := if v then 1 else 0

end ExactPatternStream.PackedRAM
end

/- Stage.CounterStackImage -/
section
namespace ExactPatternStream.CounterProof
open PackedRAM

def SlotsAt {w : ℕ} (mem : ℕ→BitVec w) (base off width : ℕ) : List ℕ → Prop
  | [] => True
  | digit::tail =>
    (∀ j < width,readBit mem base (off+j)=digit.testBit j) ∧ SlotsAt mem base (off+width) width tail

theorem slots_same {w : ℕ} {a b : ℕ→BitVec w} {base off width : ℕ} (xs : List ℕ)
    (image : SlotsAt a base off width xs)
    (bits : ∀ j,off ≤ j → readBit b base j=readBit a base j) :
    SlotsAt b base off width xs := by
  induction xs generalizing off with
  | nil => trivial
  | cons d ds ih =>
    exact ⟨fun j h => (bits _ (Nat.le_add_right _ _)).trans (image.1 j h),
      ih image.2 (fun j h=> bits j (by omega))⟩

end ExactPatternStream.CounterProof
end

/- Stage.HierarchySize -/
section
namespace ExactPatternStream.ResidualProof
open ExactPatternStream

def lemma92HierarchySize_groupProduct (B : List Level) : ℕ :=
  ∏ j ∈ Finset.range (topIndex B), ((lvl B j).c + 2)

end ExactPatternStream.ResidualProof
end

/- Stage.WeightBudget -/
section
namespace ExactPatternStream.WeightProof
open ExactPatternStream
open ResidualProof

def cost (B : List Level) (j : ℕ) := ∑ i ∈ Finset.range j, Nat.clog 2 ((lvl B i).c+2)

end ExactPatternStream.WeightProof
end

/- Stage.PackedBudget -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream ResidualProof

def hashInputWidth (σ m : ℕ) (B : List Level) (i : ℕ) : ℕ :=
  ((lvl B i).c + 2) * levelBits σ m i

end ExactPatternStream.ImplementationProof
end

/- Stage.PrimeChoice -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream MainProof

def firstPrimeAbove (x : ℕ) : ℕ := ((List.range (2*x+1)).find? (fun a => x< a ∧ a.Prime)).getD 2

theorem firstPrimeAbove_spec {x : ℕ} (hx : x≠0) :
    (firstPrimeAbove x).Prime ∧ x< firstPrimeAbove x ∧ firstPrimeAbove x≤2*x := by
  obtain ⟨r,hr,hxr,hrx⟩ := Nat.exists_prime_lt_and_le_two_mul x hx
  have hex : ∃ a∈List.range (2*x+1), (decide (x< a ∧ a.Prime)) = true :=
    ⟨r,List.mem_range.mpr (by omega),by simp [hxr,hr]⟩
  unfold firstPrimeAbove
  cases h : (List.range (2*x+1)).find? (fun a => decide (x< a ∧ a.Prime)) with
  | some y =>
    have hcond := List.find?_some h
    have hmem := List.mem_of_find?_eq_some h
    simp only [decide_eq_true_eq] at hcond
    simp only [List.mem_range] at hmem
    change y.Prime ∧ x< y ∧ y≤2*x
    exact ⟨hcond.2,hcond.1,by omega⟩
  | none =>
    obtain ⟨a,ha,hy⟩ := hex
    have hno := List.find?_eq_none.mp h a ha
    simp [hy] at hno

def residualPrime (_n m σ : ℕ) : Nat.Primes :=
  let X := 2^(4*bigL σ m)
  ⟨firstPrimeAbove X,(firstPrimeAbove_spec (x:=X) (by dsimp [X]; positivity)).1⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.CounterEstimates -/
section
namespace ExactPatternStream.CounterProof
open ExactPatternStream

theorem round_spec (k x : ℕ) :
    IsCounter k (roundK k x) ∧ val (roundK k x)≤ x ∧
      x*2^k ≤ (2^k+1)*val (roundK k x) := by
  by_cases hx : x=0
  · subst x
    simp [roundK,IsCounter,val]
  let u := Nat.log 2 x
  let s := u-k
  let d := 2^s
  have hd : 0< d := by dsimp [d]; positivity
  have hx2 : 2^u ≤ x := Nat.pow_log_le_self 2 hx
  have hx3 : x<2^(u+1) := Nat.lt_pow_succ_log_self (by decide) x
  have hround : roundK k x=(x/d,s) := by simp [roundK,hx,u,s,d]
  rw [hround]
  have hval : val (x/d,s)=x/d*d := rfl
  rw [hval]
  by_cases hs : u≤ k
  · have hs0 : s=0 := by dsimp [s]; omega
    have hd1 : d=1 := by simp [d,hs0]
    have hM : x<2^(k+1) := hx3.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    simp [hd1,hs0,IsCounter,hM]
    nlinarith
  · have he : k+s=u := by dsimp [s]; omega
    have hfac : 2^k*d=2^u := by rw [← he, pow_add]
    have hfac' : 2^(k+1)*d=2^(u+1) := by rw [pow_succ, pow_succ]; nlinarith [hfac]
    have hlow : 2^k≤ x/d := (Nat.le_div_iff_mul_le hd).mpr (hfac.le.trans hx2)
    have hup : x/d<2^(k+1) := (Nat.div_lt_iff_lt_mul hd).mpr (hx3.trans_eq hfac'.symm)
    have hrest : x≤ x/d*d+d := by
      have hh := Nat.mod_add_div x d
      have hh' := Nat.mod_lt x hd
      rw [Nat.mul_comm d] at hh
      omega
    refine ⟨⟨hup, fun h => (Nat.not_lt_of_ge hlow h).elim⟩,Nat.div_mul_le_self _ _,?_⟩
    calc
      _ ≤ (x/d*d+d)*2^k := Nat.mul_le_mul_right _ hrest
      _ ≤ _ := by nlinarith [Nat.mul_le_mul_right d hlow]

theorem round_upper (k x : ℕ) :
    (x:ℝ) ≤ Real.exp ((2:ℝ)⁻¹^k) * (val (roundK k x):ℝ) := by
  have h := (round_spec k x).2.2
  let v : ℝ := val (roundK k x)
  have hc : (x:ℝ)*(2:ℝ)^k ≤ ((2:ℝ)^k+1)*v := by dsimp [v]; exact_mod_cast h
  have hp : 0<(2:ℝ)^k := by positivity
  have hh : (x:ℝ) ≤ (((2:ℝ)^k+1)*v)/(2:ℝ)^k := (le_div_iff₀ hp).mpr hc
  calc
    _ ≤ (((2:ℝ)^k+1)*v)/(2:ℝ)^k := hh
    _ = ((2:ℝ)⁻¹^k+1)*v := by rw [inv_pow]; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (by dsimp [v]; positivity)

theorem merge_spec (k : ℕ) (zs : List (ℕ×ℕ)) (hv : ∀ z∈zs, IsCounter k z) :
    (∀ z∈mergePairs k zs, IsCounter k z) ∧
    ((mergePairs k zs).map val).sum ≤ (zs.map val).sum ∧
    ((zs.map val).sum:ℝ) ≤ Real.exp ((2:ℝ)⁻¹^k) * (((mergePairs k zs).map val).sum:ℝ) := by
  induction zs using List.twoStepInduction with
  | nil => simp [mergePairs]
  | singleton x =>
    have he : 1≤ Real.exp ((2:ℝ)⁻¹^k) := Real.one_le_exp_iff.mpr (by positivity)
    simpa [mergePairs,hv] using
      (show IsCounter k x ∧ (val x : ℝ)≤ Real.exp ((2:ℝ)⁻¹^k)*(val x:ℝ) from
        ⟨hv _ (by simp),le_mul_of_one_le_left (by positivity) he⟩)
  | cons_cons x y xs ih =>
    have hi := ih (fun z hz => hv z (by simp [hz]))
    have h := round_spec k (val x+val y)
    have h' := round_upper k (val x+val y)
    simp only [mergePairs,List.map_cons,List.sum_cons,Nat.cast_add]
    refine ⟨?_,by omega,?_⟩
    · intro z hz
      exact (List.mem_cons.mp hz).elim (fun e => e ▸ h.1) (hi.1 z)
    · push_cast at h'
      linarith [hi.2.2, mul_add (Real.exp ((2:ℝ)⁻¹^k))
        (val (roundK k (val x+val y)):ℝ) (((mergePairs k xs).map val).sum:ℝ)]

theorem merge_len (k : ℕ) (zs : List (ℕ×ℕ)) :
    (mergePairs k zs).length = (zs.length+1)/2 := by
  induction zs using List.twoStepInduction with
  | nil => rfl
  | singleton _ => simp [mergePairs]
  | cons_cons _ _ _ ih => simp only [mergePairs,List.length_cons,ih]; omega

end ExactPatternStream.CounterProof
end

/- Stage.PairPipeline -/
section
namespace ExactPatternStream.CounterProof
open ExactPatternStream

def Pipe (C : Type) : ℕ → Type
  | 0 => C
  | t+1 => Option C × Pipe C t

def pipeInit {C : Type} (d : C) : (t : ℕ) → Pipe C t
  | 0 => d
  | t+1 => (none,pipeInit d t)

def pipeOut {C : Type} : (t : ℕ) → Pipe C t → C
  | 0, s => s
  | t+1, s => pipeOut t s.2

def pipeStep {C : Type} (op : C → C → C) : (t : ℕ) → Pipe C t → C → Pipe C t
  | 0, _, x => x
  | t+1, (none,s), x => (some x,s)
  | t+1, (some y,s), x => (none,pipeStep op t s (op y x))

def pairs {C : Type} (op : C → C → C) : List C → List C
  | x::y::xs => op x y :: pairs op xs
  | xs => xs

theorem pipe_even {C : Type} (op : C → C → C) (t : ℕ) (xs : List C)
    (h : xs.length%2=0) (s : Pipe C t) :
    xs.foldl (pipeStep op (t+1)) (none,s) = (none,(pairs op xs).foldl (pipeStep op t) s) := by
  induction xs using List.twoStepInduction generalizing s with
  | nil => rfl
  | singleton _ => simp at h
  | cons_cons x y xs ih =>
    simp only [List.length_cons] at h
    exact ih (by omega) (pipeStep op t s (op x y))

def lemma92PairPipeline_pipeFT {C : Type} [Fintype C] : (t : ℕ) → Fintype (Pipe C t)
  | 0 => inferInstanceAs (Fintype C)
  | t+1 => by
    letI := lemma92PairPipeline_pipeFT (C:=C) t
    exact inferInstanceAs (Fintype (Option C × Pipe C t))

instance {C : Type} [Fintype C] (t : ℕ) : Fintype (Pipe C t) := lemma92PairPipeline_pipeFT t

theorem pipe_card {C : Type} [Fintype C] (t : ℕ) :
    Fintype.card (Pipe C t)=(Fintype.card C+1)^t * Fintype.card C := by
  induction t with
  | zero => rw [pow_zero,one_mul]; rfl
  | succ t ih =>
    change Fintype.card (Option C × Pipe C t) = _
    rw [Fintype.card_prod,Fintype.card_option,ih,pow_succ]
    ring

theorem evaluator_of_states {Q A B : Type} [Fintype Q] (q : Q) (step : Q → A → Q) (out : Q → B)
    (b : ℕ) (hb : Fintype.card Q ≤ 2^b) :
    ∃ ev : Evaluator Unit A B, ev.bits=b ∧ ∀ xs : List A, ev.run () xs=out (xs.foldl step q) := by
  classical
  letI : Nonempty Q := ⟨q⟩
  obtain ⟨e : Q ↪ (Fin b → Bool)⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card Q ≤ Fintype.card (Fin b → Bool) by simpa using hb)
  let dec := Function.invFun e
  have inv (a : Q) : dec (e a) = a := Function.leftInverse_invFun e.injective a
  let ev : Evaluator Unit A B := ⟨b,fun _ => e q,fun s x => e (step (dec s) x),fun s => out (dec s)⟩
  refine ⟨ev,rfl,?_⟩
  have aux (xs : List A) (s : Q) : xs.foldl ev.step (e s) = e (xs.foldl step s) := by
    induction xs generalizing s with
    | nil => rfl
    | cons x xs ih => simpa [ev,List.foldl_cons,inv] using ih (step s x)
  intro xs
  change out (dec (xs.foldl ev.step (e q))) = _
  rw [aux,inv]

end ExactPatternStream.CounterProof
end

/- Stage.CounterReading -/
section
namespace ExactPatternStream.CounterProof
open ExactPatternStream

abbrev Cell (k N : ℕ) := Fin (2^(k+1)) × Fin (Nat.log 2 N+1)

def pack (k N : ℕ) (z : ℕ × ℕ) : Cell k N :=
  (⟨z.1 % 2^(k+1),Nat.mod_lt _ (by positivity)⟩,
   ⟨z.2 % (Nat.log 2 N+1),Nat.mod_lt _ (by omega)⟩)

def unpack {k N : ℕ} (z : Cell k N) : ℕ × ℕ := (z.1.val,z.2.val)

theorem unpack_pack {k N : ℕ} {z : ℕ × ℕ} (h : IsCounter k z) (hN : val z≤ N) :
    unpack (pack k N z)=z := by
  have hs : z.2≤ Nat.log 2 N := by
    by_cases hm : z.1=0
    · rw [h.2 (by rw [hm]; positivity)]; omega
    · apply Nat.le_log_of_pow_le (by decide)
      exact (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hm)).trans hN
  exact Prod.ext (Nat.mod_eq_of_lt h.1) (Nat.mod_eq_of_lt (by omega))

def cellMerge (k N : ℕ) (x y : Cell k N) : Cell k N :=
  pack k N (roundK k (val (unpack x)+val (unpack y)))

theorem pairs_pack (k N : ℕ) (xs : List (ℕ×ℕ)) (hv : ∀ z∈xs, IsCounter k z)
    (hN : (xs.map val).sum≤ N) :
    pairs (cellMerge k N) (xs.map (pack k N)) = (mergePairs k xs).map (pack k N) := by
  induction xs using List.twoStepInduction with
  | nil => rfl
  | singleton x => simp [pairs,mergePairs]
  | cons_cons x y xs ih =>
    have hx : val x≤ N := by simp only [List.map_cons,List.sum_cons] at hN; omega
    have hy : val y≤ N := by simp only [List.map_cons,List.sum_cons] at hN; omega
    have ht : (xs.map val).sum≤ N := by simp only [List.map_cons,List.sum_cons] at hN; omega
    have h := ih (fun z hz => hv z (by simp [hz])) ht
    simp only [List.map_cons,pairs,mergePairs,cellMerge,
      unpack_pack (hv x (by simp)) hx,unpack_pack (hv y (by simp)) hy,h]

theorem pipeline_reads (k N t : ℕ) (xs : List (ℕ×ℕ)) (hl : xs.length=2^t)
    (hv : ∀ z∈xs, IsCounter k z) (hN : (xs.map val).sum≤ N) :
    unpack (pipeOut t ((xs.map (pack k N)).foldl (pipeStep (cellMerge k N) t)
      (pipeInit (pack k N (0,0)) t))) = (((mergePairs k)^[t] xs).headD (0,0)) := by
  induction t generalizing xs with
  | zero =>
    have he : xs.length=1 := by simpa using hl
    obtain ⟨z,rfl⟩ := List.length_eq_one_iff.mp he
    change unpack (pack k N z) = z
    exact unpack_pack (hv z (by simp)) (by simpa using hN)
  | succ t ih =>
    let op := cellMerge k N
    let d := pack k N (0,0)
    have hEven : (xs.map (pack k N)).length%2=0 := by simp [hl,pow_succ]
    have hp := pipe_even op t (xs.map (pack k N)) hEven (pipeInit d t)
    have hpp : pairs op (xs.map (pack k N))=(mergePairs k xs).map (pack k N) :=
      pairs_pack k N xs hv hN
    rw [hpp] at hp
    have hs := merge_spec k xs hv
    have hl' : (mergePairs k xs).length=2^t := by rw [merge_len,hl,pow_succ]; omega
    specialize ih (mergePairs k xs) hl' hs.1 (hs.2.1.trans hN)
    change unpack (pipeOut (t+1) ((xs.map (pack k N)).foldl (pipeStep op (t+1))
      (none,pipeInit d t))) = _
    rw [hp]
    exact ih

def slotBits (k N : ℕ) := k+2+Nat.clog 2 (Nat.log 2 N+1)

theorem state_bound (k N t : ℕ) :
    Fintype.card (Pipe (Cell k N) t) ≤ 2^((t+1)*slotBits k N) := by
  let A := 2^(k+1)
  let C := Nat.log 2 N+1
  let a := Nat.clog 2 C
  have hC : C≤2^a := Nat.le_pow_clog (by decide) _
  have hc : Fintype.card (Cell k N)=A*C := by simp [A,C,Cell]
  have hslot : Fintype.card (Cell k N)+1 ≤ 2^slotBits k N := by
    rw [hc]
    have ha : 1≤ A*C := by change 0<2^(k+1)*(Nat.log 2 N+1); positivity
    have h := Nat.mul_le_mul_left A hC
    have he : 2^slotBits k N=2*(A*2^a) := by
      change 2^((k+1+1)+a)=_
      rw [pow_add (2:ℕ) (k+1+1) a,pow_succ (a:=(2:ℕ)) (k+1)]
      dsimp [A]; ring
    rw [he]
    omega
  rw [pipe_card]
  calc
    _ ≤ (2^slotBits k N)^t * 2^slotBits k N :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hslot _) (by omega)
    _ = _ := by rw [← pow_succ, ← pow_mul, Nat.mul_comm]

theorem counter_reader (k r N : ℕ) :
    ∃ ev : Evaluator Unit (ℕ×ℕ) (ℕ×ℕ), ev.bits=(Nat.clog 2 r+1)*slotBits k N ∧
      ∀ zs : List (ℕ×ℕ), zs.length=r → (∀ z∈zs, IsCounter k z) →
        (zs.map val).sum≤ N → ev.run () zs=sumK k zs := by
  let t := Nat.clog 2 r
  let d := pack k N (0,0)
  let op := cellMerge k N
  let q := pipeInit d t
  let step (st : Pipe (Cell k N) t) (x : ℕ×ℕ) := pipeStep op t st (pack k N x)
  let zeros := List.replicate (2^t-r) ((0,0) : ℕ×ℕ)
  let out (st : Pipe (Cell k N) t) :=
    unpack (pipeOut t ((zeros.map (pack k N)).foldl (pipeStep op t) st))
  obtain ⟨ev,hbits,hrun⟩ := evaluator_of_states q step out _ (state_bound k N t)
  refine ⟨ev,hbits,?_⟩
  intro zs hlen hv hN
  let padded := zs++zeros
  have hp : padded.length=2^t := by
    have h := Nat.le_pow_clog (by decide : 1<2) r
    simp [padded,zeros,hlen,t]; omega
  have hv' : ∀ z∈padded, IsCounter k z := by
    intro z hz
    rcases List.mem_append.mp hz with h|h
    · exact hv _ h
    · have he := (List.mem_replicate.mp h).2
      subst z
      simp [IsCounter]
  have hN' : (padded.map val).sum≤ N := by simpa [padded,zeros,val] using hN
  rw [hrun]
  have h := pipeline_reads k N t padded hp hv' hN'
  change out (zs.foldl step q) = _
  have he : out (zs.foldl step q) =
      unpack (pipeOut t ((padded.map (pack k N)).foldl (pipeStep op t) q)) := by
    simp only [out,padded,List.map_append,List.foldl_append,List.foldl_map,step,Function.comp_def]
  rw [he,h]
  simp [sumK,hlen,t,padded,zeros]

end ExactPatternStream.CounterProof
end

/- Stage.StreamingTrigger -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream

abbrev TriggerState (c : ℕ) := Fin (c+2) × Bool

def triggerStart (c : ℕ) (first : Bool) : TriggerState c := (0,first)

def triggerRead (u : Label) (c : ℕ) (q : TriggerState c) (a : Label) : TriggerState c :=
  if a=u then (⟨min (q.1.val+1) (c+1),by omega⟩,q.2) else (0,alphaOf a)

def eligible (u : Label) {c : ℕ} (q : TriggerState c) (k : ℕ) : Prop :=
  k≤ q.1.val ∧ (if k < q.1.val then alphaOf u else q.2)=true

def boundary (first : Bool) (s : List Label) := (s.getLast?.map alphaOf).getD first

def ActiveSuffix (u : Label) (first : Bool) (S : List Label) (k : ℕ) : Prop :=
  ∃ U, S=U++List.replicate k u ∧ boundary first U=true

def triggerHit (u v : Label) (c : ℕ) (q : TriggerState c) (a : Label) : Bool :=
  decide (a=v) && decide (c≤ q.1.val) && (if c < q.1.val then alphaOf u else q.2)

end ExactPatternStream.ImplementationProof
end

/- Stage.PackedBudgetState -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream ResidualProof

def levelAuxBits (σ m n : ℕ) (B : List Level) (i : ℕ) :=
  let c := (lvl B i).c
  let d := Nat.clog 2 (c+2)
  2 * levelBits σ m i + Nat.clog 2 (Fintype.card (TriggerState c)) + d +
    3 + (d+1)*CounterProof.slotBits (kCnt σ m) n

end ExactPatternStream.ImplementationProof
end

/- Stage.HashCodes -/
section
namespace ExactPatternStream.HashProof
open ExactPatternStream

def bitStep (a : ℕ) (b : Bool) := 2*a + (if b then 1 else 0)

theorem bit_fold (s : List Bool) (a : ℕ) :
    s.foldl bitStep a=a*2^s.length+bitsVal s := by
  induction s generalizing a with
  | nil => simp [bitsVal]
  | cons x xs ih =>
    change xs.foldl bitStep (bitStep a x) =
      a*2^(xs.length+1) + xs.foldl bitStep (bitStep 0 x)
    rw [ih,ih,pow_succ]
    cases x <;> simp [bitStep] <;> ring

theorem bits_cons (x : Bool) (s : List Bool) :
    bitsVal (x::s)=(if x then 1 else 0)*2^s.length+bitsVal s := by
  change s.foldl bitStep (bitStep 0 x)=_
  rw [bit_fold]
  simp [bitStep]

theorem bits_bound (x : List Bool) : bitsVal x<2^x.length := by
  induction x with
  | nil => decide
  | cons b s ih =>
    rw [bits_cons,List.length_cons,pow_succ]
    cases b <;> simp <;> omega

theorem bits_injective {x y : List Bool} (hl : x.length=y.length) (hv : bitsVal x=bitsVal y) : x=y := by
  induction x generalizing y with
  | nil => simpa using hl.symm
  | cons a x ih =>
    cases y with
    | nil => simp at hl
    | cons b y =>
      simp only [List.length_cons,Nat.add_right_cancel_iff] at hl
      rw [bits_cons,bits_cons,hl] at hv
      have hx := bits_bound x
      have hy := bits_bound y
      rw [hl] at hx
      cases a <;> cases b <;> simp only [Bool.false_eq_true,if_false,zero_mul,zero_add,
        ↓reduceIte,one_mul] at hv <;> first | omega | congr 1; apply ih hl; omega

theorem prime_interval (b : ℕ) (hb : 4 ≤ b) :
    2^(hashQ b-1) ≤ hashPrime b ∧ hashPrime b  ≤ 2^hashQ b := by
  have hq : 1 ≤ hashQ b := by dsimp [hashQ]; omega
  have h := Nat.find_spec (Nat.exists_infinite_primes (2^(hashQ b-1)))
  obtain ⟨r,hr,hr1,hr2⟩ := Nat.exists_prime_lt_and_le_two_mul (2^(hashQ b-1)) (by positivity)
  refine ⟨h.1,?_⟩
  calc
    hashPrime b  ≤  r := Nat.find_min' _ ⟨hr1.le,hr⟩
    _  ≤  2*2^(hashQ b-1) := hr2
    _ = _ := by rw [← pow_succ',Nat.sub_add_cancel hq]

end ExactPatternStream.HashProof
end

/- Stage.CountHeader -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream

def countHeader (c : ℕ) : List Bool :=
  let d := Nat.clog 2 (c+2)
  List.replicate d true ++ [false] ++ natBits d c

end ExactPatternStream.ImplementationProof
end

/- Stage.CountRecordBudget -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream ResidualProof

def countHashBits (σ m i c : ℕ) :=
  170*hashB σ m*(3*Nat.clog 2 (c+2)+(if i=0 then bigL σ m else 0))

def countPayloadBits (σ m n i c : ℕ) :=
  let d := Nat.clog 2 (c+2)
  2*countHashBits σ m i c + 2*levelBits σ m i + Nat.clog 2 (2*(c+2)) + 2*d +
    (d+1)*CounterProof.slotBits (kCnt σ m) n + 5

end ExactPatternStream.ImplementationProof
end

/- Stage.PackedCharge -/
section
namespace ExactPatternStream.PackedRAM
open DynBrooks MachineProof

def footprint (base bits w : ℕ) : Finset ℕ :=
  Finset.range (base+(bits+w-1)/w)

end ExactPatternStream.PackedRAM
end

/- Stage.StraightLine -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

def FallThrough : Instr → Prop
  | .halt | .jmp _ | .bltz _ _ | .read _ => False
  | _ => True

def atBase {w : ℕ} (base : ℕ) (c : Config w) : Config w :=
  {c with pc := base+c.pc}

end ExactPatternStream.MachineProof
end

/- Stage.PackedAccess -/
section
namespace ExactPatternStream.PackedRAM
open DynBrooks MachineProof

def getProgram : Program :=
  [.udiv 5 1 2, .add 5 3 5, .umod 6 1 2, .load 7 5, .shr 7 7 6, .one 8, .band 7 7 8]

def addr {w : ℕ} (c : Config w) := (c.mem 3 + (c.mem 1 / c.mem 2)).toNat
def offset {w : ℕ} (c : Config w) := (c.mem 1).toNat % (c.mem 2).toNat

end ExactPatternStream.PackedRAM
end

/- Stage.InlineBoundary -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

def offsetInstr (b : ℕ) : Instr → Instr
  | .bltz r j => .bltz r (b+j)
  | .jmp j => .jmp (b+j)
  | i => i

def AtBoundary (P Q : Program) (b stop : ℕ) : Prop :=
  ∀ i< stop, P[b+i]?=(Q[i]?).map (offsetInstr b)

end ExactPatternStream.MachineProof
end

/- Stage.PackedRecordNavigation -/
section
namespace ExactPatternStream.PackedRAM
open DynBrooks MachineProof ImplementationProof

def scanCountCode : Program :=
  [.sub 10 1 1, .sub 12 1 1] ++ getProgram ++
  [.add 1 1 8, .sub 7 7 8, .bltz 7 14, .add 10 10 8, .jmp 2,
   .bor 11 10 10, .sub 7 11 8, .bltz 7 29] ++ getProgram ++
  [.add 1 1 8, .add 12 12 12, .add 12 12 7, .sub 11 11 8, .jmp 15]

def scanCountCells : Finset ℕ := {1,5,6,7,8,10,11,12}

def lemma92PackedRecordNavigation_ScanReadOnly (R : Finset ℕ) : Instr → Prop
  | .read _ | .coin _ | .write _ => False
  | instr => WritesWithin R instr

def HeaderImage {w : ℕ} (q : Config w) (base start : ℕ) (bits : List Bool) : Prop :=
  ∀ i< bits.length,readBit q.mem base (start+i)=bits[i]?.getD false

def lemma92PackedRecordNavigation_unaryBitState {w : ℕ} (r : Config w) (separator : Bool) : Config w :=
  { (r.assign 1 (r.mem 1+r.mem 8)).assign 7 (r.mem 7-r.mem 8) with
    pc := if separator then 14 else 12 }

def lemma92PackedRecordNavigation_binaryGateState {w : ℕ} (q : Config w) (empty : Bool) : Config w :=
  { q.assign 7 (q.mem 11-q.mem 8) with pc:=if empty then 29 else 17 }

end ExactPatternStream.PackedRAM
end

/- Stage.PackedRecordScan -/
section
namespace ExactPatternStream.ImplementationProof

def recordHeap : List (ℕ × List Bool) → List Bool
  | [] => []
  | (c,xs)::frames => countHeader c ++ (xs ++ recordHeap frames)

end ExactPatternStream.ImplementationProof
end

/- Stage.CounterRecordSlotFields -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks PackedRAM ImplementationProof

def counterField (width x : ℕ) : List Bool :=
  List.ofFn fun j : Fin width => x.testBit j.val

def counterFields (width : ℕ) (ds : List ℕ) : List Bool :=
  ds.flatMap (counterField width)

def counterRecordPrefix (hashWidth labelWidth c : ℕ)
    (seed hash : Fin hashWidth → Bool) (u v : Fin labelWidth → Bool)
    (trigger : Fin (c+2) × Bool) (residue countdown : Fin (c+2)) : List Bool :=
  List.ofFn seed ++ List.ofFn hash ++ List.ofFn u ++ List.ofFn v ++
    counterField (Nat.clog 2 (2*(c+2))) (2*trigger.1.val + trigger.2.toNat) ++
    counterField (Nat.clog 2 (c+2)) residue.val ++ counterField (Nat.clog 2 (c+2)) countdown.val

end ExactPatternStream.CounterProof
end

/- Stage.CountRecordControlCodec -/
section
namespace ExactPatternStream.CounterProof

def counterReaderSlice {R : ℕ} (r : Fin R→Bool) (off width : ℕ) (j : Fin width) : Bool :=
  if h : off+j.val< R then r ⟨off+j.val,h⟩ else false

abbrev CountedFieldState (S : Type) (u c R : ℕ) :=
  S × (Fin u→Bool) × (Fin u→Bool) ×
    (((Fin (c+2) × Bool) × Fin (c+2)) × Fin (c+2) × (Fin R→Bool) × Bool)

def countedCallbackFields {S : Type} {h u c R : ℕ} (seedCode : S→Fin h→Bool)
    (tailWidth : ℕ) (st : CountedFieldState S u c R) : List Bool :=
  let loc := st.2.2.2
  let reader := loc.2.2.1
  counterRecordPrefix h u c (seedCode st.1) (counterReaderSlice reader 0 h)
    st.2.1 st.2.2.1 loc.1.1 loc.1.2 loc.2.1 ++
    (List.ofFn (counterReaderSlice reader h tailWidth) ++ [loc.2.2.2,false])

end ExactPatternStream.CounterProof
end

/- Stage.CounterSeedCoordinates -/
section
namespace ExactPatternStream.CounterProof

def counterSeedBit {D : Nat} (row : Fin D → Nat × Nat) (q pos : Nat) : Bool :=
  if h : pos/q/2 < D then
    if q=0 then false else
      let xy := row ⟨pos/q/2,h⟩
      (if pos/q%2=0 then xy.1 else xy.2).testBit (pos%q)
  else false

end ExactPatternStream.CounterProof
end

/- Stage.HashDimensions -/
section
namespace ExactPatternStream.HashProof
open ExactPatternStream

theorem at_least_three_blocks {L b : ℕ} (hL : b< L) (hb : 4≤ b) : 3≤ hashBlocks L b := by
  let w:=hashQ b-1
  have hw : 0< w := by dsimp [w,hashQ]; omega
  change 3≤(L+w-1)/w
  apply (Nat.le_div_iff_mul_le hw).mpr
  dsimp [w,hashQ]; omega

theorem lemma92HashDimensions_reduced_len {F : Type*} [Field F] (a b : F) (x : List F) :
    (mabD a b x).length=dNext x.length := by
  match x with
  | [] | [_] | [_,_] => norm_num [mabD,dNext]
  | _::_::_::xs => simp only [mabD,List.length_cons,lemma92HashDimensions_reduced_len a b xs,dNext]; omega

theorem rounds_reach (d : ℕ) (hd : 2≤ d) : dNext^[roundsD d] d=2 := by
  have existsRound (n : ℕ) (hn : 2≤ n) : ∃ t, dNext^[t] n=2 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases he : n=2
      · exact ⟨0,he⟩
      obtain ⟨t,ht⟩:=ih (dNext n) (by dsimp [dNext]; omega) (by dsimp [dNext]; omega)
      exact ⟨t+1, by rw [Function.iterate_succ_apply,ht]⟩
  exact Nat.sInf_mem (existsRound d hd)

theorem rounds_len {F : Type*} [Field F] (s : List (F×F)) (x : List F) :
    (applyRounds s x).length=dNext^[s.length] x.length := by
  induction s generalizing x with
  | nil => rfl
  | cons p s ih =>
    change (applyRounds s (mabD p.1 p.2 x)).length=_
    rw [ih,lemma92HashDimensions_reduced_len,List.length_cons,Function.iterate_succ_apply]

end ExactPatternStream.HashProof
end

/- Stage.HashRate -/
section
namespace ExactPatternStream.HashProof
open ExactPatternStream

theorem lemma92HashRate_log_compare {x v : ℝ} (hx : 0 < x) (hv : 2 ≤ v) (he : x ≤ 8*v) :
    Real.logb 2 x ≤ 4*Real.logb 2 v := by
  have h2 : (1:ℝ) < 2 := by norm_num
  have hv' : 1 ≤ Real.logb 2 v := by
    simpa [Real.logb_self_eq_one h2] using Real.logb_le_logb_of_le h2 (by norm_num : (0:ℝ) < 2) hv
  have h:=Real.logb_le_logb_of_le h2 hx he
  rw [Real.logb_mul (by norm_num) (by linarith : v≠0)] at h
  have he8 : Real.logb 2 (8:ℝ)=3 := by
    rw [show (8:ℝ)=2^3 by norm_num,Real.logb_pow,Real.logb_self_eq_one h2]; norm_num
  linarith

theorem hash_factors {L b m : ℕ} (hL : b < L) (hb : 4 ≤ b) (hm : 1 ≤ m) :
    let v:=(2:ℝ)+(m:ℝ)*L/b
    Real.logb 2 (hashBlocks L b) ≤ 4*Real.logb 2 v ∧
    Real.logb 2 ((m:ℝ)*hashBlocks L b) ≤ 4*Real.logb 2 v ∧
    (2:ℝ)^((b:ℝ)/2) ≤ 4*(hashPrime b:ℝ) := by
  let w:=hashQ b-1
  let d:=hashBlocks L b
  have hwb : b ≤ 5*w := by dsimp [w,hashQ]; omega
  have hdw : d*w ≤ L+w := (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)  
  have hb0 : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hbR : (b:ℝ) ≤ 5*w := by exact_mod_cast hwb
  have hdR : (d:ℝ)*w ≤ (L:ℝ)+w := by exact_mod_cast hdw
  have hwr : (0:ℝ) < w := by exact_mod_cast (by dsimp [w,hashQ]; omega : 0 < w)
  have hdim : (d:ℝ) ≤ 1+5*(L:ℝ)/b := by
    have h0 : (0:ℝ) ≤ L := by positivity
    have h1 : (0:ℝ) ≤ d-1 := by
      have h:=at_least_three_blocks hL hb
      have h' : (3:ℝ) ≤ d := by exact_mod_cast h
      linarith
    rw [←sub_le_iff_le_add',le_div_iff₀ hb0]
    nlinarith [mul_le_mul_of_nonneg_right hbR h1]
  let v:=(2:ℝ)+(m:ℝ)*L/b
  have hmR : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hLR : (b:ℝ) ≤ L := by exact_mod_cast hL.le
  have hv : 2 ≤ v := by dsimp [v]; exact le_add_of_nonneg_right (by positivity)
  have hdpos : (0:ℝ) < d := by exact_mod_cast (show 0 < d from lt_of_lt_of_le (by decide) (at_least_three_blocks hL hb))
  have hmpos : (0:ℝ)  <  m := by linarith
  have hmul : (m:ℝ)*d ≤ 8*v := by
    have h1:=mul_le_mul_of_nonneg_left hdim hmpos.le
    have hm1 : (m:ℝ) ≤ (m:ℝ)*L/b := (le_div_iff₀ hb0).mpr (mul_le_mul_of_nonneg_left hLR hmpos.le)
    dsimp [v]; calc
      _  ≤ m*(1+5*(L:ℝ)/b) := h1
      _ = m+5*((m:ℝ)*L/b) := by ring
      _  ≤ _ := by linarith
  refine ⟨lemma92HashRate_log_compare hdpos hv ((le_mul_of_one_le_left hdpos.le hmR).trans hmul),
    lemma92HashRate_log_compare (mul_pos hmpos hdpos) hv hmul,?_⟩
  let q:=hashQ b-1
  have heNat : b ≤ 2*(q+2) := by dsimp [q,hashQ]; omega
  have he : (b:ℝ)/2 ≤ ((q+2:ℕ):ℝ) := by
    have h : (b:ℝ) ≤ 2*((q:ℝ)+2) := by exact_mod_cast heNat
    push_cast; linarith
  calc
    _  ≤ (2:ℝ)^((q+2:ℕ):ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) he
    _ = 4*(2:ℝ)^q := by rw [Real.rpow_natCast,pow_add]; ring
    _  ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast (prime_interval b hb).1) (by norm_num)

end ExactPatternStream.HashProof
end

/- Stage.HashStreamBudget -/
section
namespace ExactPatternStream.HashProof
open ExactPatternStream

theorem projection_rounds_log {d : ℕ} (hd : 3 ≤ d) :
    (roundsD d : ℝ) ≤ 4 * Real.logb 2 d := by
  let next := ExactPatternStream.dNext
  have step (x : ℕ) (hx : 2 ≤ x) : 2 ≤ next x := by dsimp [next, ExactPatternStream.dNext]; omega
  have half (x : ℕ) (hx : 2 ≤ x) : 2 * (next (next x) - 2) ≤ x - 2 := by
    dsimp [next, ExactPatternStream.dNext]; omega
  have iter (t : ℕ) : 2 ≤ next^[2*t] d ∧ 2^t * (next^[2*t] d - 2) ≤ d - 2 := by
    induction t with
    | zero => simp [show 2 ≤ d by omega]
    | succ t ih =>
      rw [show 2 * (t+1) = 2 + 2*t by omega, Function.iterate_add_apply]
      change 2 ≤ next (next (next^[2*t] d)) ∧ _
      refine ⟨step _ (step _ ih.1), ?_⟩
      rw [pow_succ, Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ (half _ ih.1)).trans ih.2
  let t := Nat.log 2 d + 1
  have hlt : d < 2^t := Nat.lt_pow_succ_log_self (by decide) d
  obtain ⟨hmin, hprod⟩ := iter t
  have hlast : next^[2*t] d = 2 := by
    by_contra hh
    have hn : 0 < next^[2*t] d - 2 := by omega
    have := Nat.le_mul_of_pos_right (2^t) hn
    omega
  have hrounds : roundsD d ≤ 2*t := Nat.sInf_le hlast
  have hcast : (roundsD d : ℝ) ≤ 2*((Nat.log 2 d : ℕ) + 1 : ℝ) := by exact_mod_cast hrounds
  have hn := Real.natLog_le_logb d 2
  have hlo : 1 ≤ Real.logb 2 d := by
    calc
      1 = Real.logb 2 2 := by norm_num [Real.logb]
      _ ≤ _ := Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast (show 2 ≤ d by omega))
  push_cast at hn
  linarith

theorem projection_state_card_le (L b : ℕ) (hb : 4 ≤ b) :
    let p := hashPrime b
    let w := hashQ b - 1
    let D := hashRounds L b
    (p*p)^D * ((w+1)*2^w) * ((p*(p+1)+1)^D * (p*p)) ≤ 2^(10*b*(D+1)) := by
  let p := hashPrime b
  let w := hashQ b - 1
  let D := hashRounds L b
  have hp : p ≤ 2^b := (prime_interval b hb).2.trans (Nat.pow_le_pow_right (by decide : 0<2) (by dsimp [hashQ]; omega))
  have hw : w ≤ b := by dsimp [w,hashQ]; omega
  have hwp : w+1 ≤ 2^b := (by omega : w+1 ≤ b+1).trans (Nat.succ_le_of_lt (Nat.lt_two_pow_self))
  have hs : p*p ≤ 2^(b+b) := by rw [pow_add]; exact Nat.mul_le_mul hp hp
  have hbuf : (w+1)*2^w ≤ 2^(b+b) := by
    rw [pow_add]; exact Nat.mul_le_mul hwp (Nat.pow_le_pow_right (by decide) hw)
  have htmp : p*(p+1)+1 ≤ 2^(b+b+2) := by
    have hpos : 0 < (2:ℕ)^b := by positivity
    have hh := Nat.mul_le_mul hp (show p+1 ≤ 2^b+1 by omega)
    rw [pow_add,pow_add]; norm_num; nlinarith
  calc
    _ ≤ (2^(b+b))^D * 2^(b+b) * ((2^(b+b+2))^D * 2^(b+b)) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hs _) hbuf)
        (Nat.mul_le_mul (Nat.pow_le_pow_left htmp _) hs)
    _ = 2^((b+b)*D + (b+b) + ((b+b+2)*D + (b+b))) := by simp only [pow_add,pow_mul]
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      nlinarith [Nat.mul_le_mul_right D hb]

theorem projection_bits_le {L b : ℕ} (hL : b < L) (hb : 4 ≤ b) :
    ((10*b*(hashRounds L b+1) : ℕ) : ℝ) ≤ 170*b*Real.logb 2 (2 + (L:ℝ)/b) := by
  have hd := projection_rounds_log (at_least_three_blocks hL hb)
  have hf := (hash_factors (m:=1) hL hb (by decide)).1
  simp only [Nat.cast_one,one_mul] at hf
  have hr : hashRounds L b = roundsD (hashBlocks L b) := by
    simp [hashRounds, hL.not_ge, show ¬b≤3 by omega]
  have hge : 1 ≤ Real.logb 2 (2 + (L:ℝ)/b) := by
    calc
      1 = Real.logb 2 2 := by norm_num [Real.logb]
      _ ≤ _ := Real.logb_le_logb_of_le (by norm_num) (by norm_num) (le_add_of_nonneg_right (by positivity))
  have hround : (hashRounds L b:ℝ)+1 ≤ 17*Real.logb 2 (2+(L:ℝ)/b) := by rw [hr]; linarith
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hround (Nat.cast_nonneg (α:=ℝ) b)]

end ExactPatternStream.HashProof
end

/- Stage.CounterRecordSeedField -/
section
namespace ExactPatternStream.CounterProof
open ExactPatternStream ResidualProof ImplementationProof

def counterSeedRow {L b : ℕ} (s : HSeed L b) (r : Fin (hashRounds L b)) : ℕ × ℕ :=
  ((s r).1.val,(s r).2.val)

noncomputable def counterRecordSeed {L b cap : ℕ} (s : HSeed L b) (pos : Fin cap) : Bool :=
  counterSeedBit (counterSeedRow s) (hashQ b) pos.val

end ExactPatternStream.CounterProof
end

/- Stage.RegisterCircuit -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

inductive RegOp where
  | one | add | sub | mul | div | mod | and | or | xor | shl | shr
  deriving DecidableEq, Repr

structure Assignment where
  op : RegOp
  dst : ℕ
  left : ℕ
  right : ℕ
  deriving DecidableEq, Repr

def Assignment.instr (s : Assignment) : Instr := match s.op with
  | .one => .one s.dst
  | .add => .add s.dst s.left s.right
  | .sub => .sub s.dst s.left s.right
  | .mul => .mul s.dst s.left s.right
  | .div => .udiv s.dst s.left s.right
  | .mod => .umod s.dst s.left s.right
  | .and => .band s.dst s.left s.right
  | .or => .bor s.dst s.left s.right
  | .xor => .bxor s.dst s.left s.right
  | .shl => .shl s.dst s.left s.right
  | .shr => .shr s.dst s.left s.right

def RegOp.eval {w : ℕ} (op : RegOp) (x y : BitVec w) : BitVec w := match op with
  | .one => 1 | .add => x+y | .sub => x-y | .mul => x*y | .div => x/y | .mod => x%y
  | .and => x &&& y | .or => x ||| y | .xor => x ^^^ y
  | .shl => x <<< y.toNat | .shr => x >>> y.toNat

def Assignment.apply {w : ℕ} (s : Assignment) (mem : ℕ→BitVec w) :=
  Function.update mem s.dst (s.op.eval (mem s.left) (mem s.right))

def regEval {w : ℕ} (s : List Assignment) (mem : ℕ→BitVec w) :=
  s.foldl (fun m a=> a.apply m) mem

def regCells (s : List Assignment) : Finset ℕ := (s.map Assignment.dst).toFinset

end ExactPatternStream.MachineProof
end

/- Stage.PackedLayout -/
section
namespace ExactPatternStream.PackedRAM
open DynBrooks MachineProof

def startBit (width : ℕ → ℕ) (i : ℕ) := ∑ j ∈ Finset.range i, width j

end ExactPatternStream.PackedRAM
end

/- Stage.PackedRecordSeek -/
section
namespace ExactPatternStream.PackedRAM
open DynBrooks MachineProof ImplementationProof

def countRecordBits (σ m n : ℕ) (counts : ℕ→ℕ) (i : ℕ) : ℕ :=
  (countHeader (counts i)).length + countPayloadBits σ m n i (counts i)

end ExactPatternStream.PackedRAM
end

/- Stage.PackedRecordHeapSeek -/
section
namespace ExactPatternStream.PackedRAM
open DynBrooks ImplementationProof

def countRecordHeap (height : ℕ) (counts : ℕ→ℕ) (payload : ℕ→List Bool) : List Bool :=
  recordHeap ((List.range height).map (fun i => (counts i,payload i)))

end ExactPatternStream.PackedRAM
end

/- Stage.LabelCode -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream

inductive Coded (σ m : ℕ) : ℕ → Label → Prop where
  | raw {a} (h : a< σ) : Coded σ m 0 (.raw a)
  | guard : Coded σ m 0 .guard
  | marker (i) : Coded σ m i (.marker i)
  | node {i y z a} (hw : y.length=hashB σ m) (hm : z.1<2^(kCnt σ m+1))
      (he : z.2<2^expBits σ m) : Coded σ m (i+1) (.node y z a)

theorem code_width {σ m i : ℕ} {l : Label} (h : Coded σ m i l) :
    (codeLabel σ m i l).length=levelBits σ m i := by
  cases h with
  | raw | guard => simp [codeLabel,natBits]
  | marker i => cases i <;> simp [codeLabel,levelBits,natBits] <;> omega
  | node hw _ _ => simp [codeLabel,codeCnt,bCnt,natBits,levelBits,hw]; omega

theorem key_width {σ m i : ℕ} (G : List Label) (h : ∀ a∈G,Coded σ m i a) :
    (keyOf σ m i G).length=G.length*levelBits σ m i := by
  induction G with
  | nil => simp [keyOf]
  | cons a G ih =>
    simp only [keyOf,List.flatMap_cons,List.length_append,List.length_cons]
    rw [code_width (h a (.head _)),←keyOf,ih (fun b hb => h b (.tail _ hb)),Nat.succ_mul]
    omega

end ExactPatternStream.SoundProof
end

/- Stage.PackedLabelRAM -/
section
namespace ExactPatternStream.MachineProof
open SoundProof ImplementationProof

def packedLabelWord (w σ m i : ℕ) (x : Label) : BitVec w :=
  (BitVec.ofBoolListBE (codeLabel σ m i x)).setWidth w

end ExactPatternStream.MachineProof
end

/- Stage.FirstLearnedRecordImage -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof

def learnedCallbackState {σ m i w b L : ℕ} (seed : HSeed L b) (c : ℕ) (u v : Label) :
    CountedFieldState (HSeed L b) (levelBits σ m i) c 0 :=
  (seed,fun j=>(packedLabelWord w σ m i u).toNat.testBit j.val,
    fun j=>(packedLabelWord w σ m i v).toNat.testBit j.val,
    ((0,alphaOf v),0),⟨c+1,by omega⟩,(fun _=> false),false)

end ExactPatternStream.ImplementationProof
end

/- Stage.ProjectionStream -/
section
namespace ExactPatternStream.HashProof
open ExactPatternStream

abbrev Pending (F : Type) := Option (F × Option F)

def contents {F : Type} : Pending F → List F
  | none => []
  | some (x,none) => [x]
  | some (x,some y) => [x,y]

def stageStep {F Q : Type} [Field F] (p : F×F) (emit : Q → F → Q) :
    Pending F × Q → F → Pending F × Q
  | (none,q),x => (some (x,none),q)
  | (some (a,none),q),x => (some (a,some x),q)
  | (some (a,some b),q),x => (none,emit (emit q (a+p.1*x)) (b+p.2*x))

def finishStage {F Q : Type} (emit : Q → F → Q) (s : Pending F × Q) : Q :=
  (contents s.1).foldl emit s.2

theorem stage_correct {F Q : Type} [Field F] (p : F×F) (emit : Q → F → Q)
    (xs : List F) (q : Q) :
    finishStage emit (xs.foldl (stageStep p emit) (none,q)) =
      (mabD p.1 p.2 xs).foldl emit q := by
  match xs with
  | [] | [_] | [_,_] => rfl
  | a::b::c::rest =>
    exact stage_correct p emit rest (emit (emit q (a+p.1*c)) (b+p.2*c))

def RoundState (F Q : Type) : ℕ → Type
  | 0 => Q
  | t+1 => Pending F × RoundState F Q t

def roundInit {F Q : Type} (q : Q) : (t : ℕ) → RoundState F Q t
  | 0 => q
  | t+1 => (none,roundInit q t)

def roundStep {F Q : Type} [Field F] (emit : Q → F → Q) :
    (s : List (F×F)) → RoundState F Q s.length → F → RoundState F Q s.length
  | [],q,x => emit q x
  | p::s,q,x => stageStep p (roundStep emit s) q x

def roundOut {F Q : Type} [Field F] (emit : Q → F → Q) :
    (s : List (F×F)) → RoundState F Q s.length → Q
  | [],q => q
  | _::s,q => roundOut emit s (finishStage (roundStep emit s) q)

theorem projection_stream {F Q : Type} [Field F] (emit : Q → F → Q)
    (s : List (F×F)) (xs : List F) (q : Q) :
    roundOut emit s (xs.foldl (roundStep emit s) (roundInit q s.length)) =
      (applyRounds s xs).foldl emit q := by
  induction s generalizing xs with
  | nil => rfl
  | cons p s ih =>
    change roundOut emit s (finishStage (roundStep emit s)
      (xs.foldl (stageStep p (roundStep emit s)) (none,roundInit q s.length))) = _
    rw [stage_correct]
    exact ih _

@[instance_reducible] def lemma92ProjectionStream_stateFT {F Q : Type} [Fintype F] [Fintype Q] :
    (t : ℕ) → Fintype (RoundState F Q t)
  | 0 => inferInstanceAs (Fintype Q)
  | t+1 => by
    letI := lemma92ProjectionStream_stateFT (F:=F) (Q:=Q) t
    exact inferInstanceAs (Fintype (Pending F × RoundState F Q t))

instance {F Q : Type} [Fintype F] [Fintype Q] (t : ℕ) : Fintype (RoundState F Q t) := lemma92ProjectionStream_stateFT t

theorem round_card {F Q : Type} [Fintype F] [Fintype Q] (t : ℕ) :
    Fintype.card (RoundState F Q t) =
      (Fintype.card F * (Fintype.card F+1)+1)^t * Fintype.card Q := by
  induction t with
  | zero => rw [pow_zero,one_mul]; rfl
  | succ t ih =>
    change Fintype.card (Pending F × RoundState F Q t)=_
    rw [Fintype.card_prod,ih,pow_succ]
    simp only [Pending,Fintype.card_option,Fintype.card_prod]
    ring

end ExactPatternStream.HashProof
end

/- Stage.HashReader -/
section
namespace ExactPatternStream.HashProof
open ExactPatternStream

abbrev BitBuffer (w : ℕ) := {ys : List Bool // ys.length ≤ w}

def bitBufferCode {w : ℕ} (ys : BitBuffer w) : Fin (w+1) × Fin (2^w) :=
  (⟨ys.val.length,by omega⟩,⟨bitsVal ys.val,(bits_bound _).trans_le (Nat.pow_le_pow_right (by decide) ys.property)⟩)

theorem bitBufferCode_inj (w : ℕ) : Function.Injective (@bitBufferCode w) := by
  intro x y h
  exact Subtype.ext (bits_injective (congrArg (fun z => z.1.val) h) (congrArg (fun z => z.2.val) h))

noncomputable instance (w : ℕ) : Fintype (BitBuffer w) := Fintype.ofInjective _ (bitBufferCode_inj w)

theorem buffer_card (w : ℕ) : Fintype.card (BitBuffer w) ≤ (w+1)*2^w := by
  simpa using Fintype.card_le_of_injective _ (bitBufferCode_inj w)

def emptyBuf (w : ℕ) : BitBuffer w := ⟨[],by simp⟩

def blockStep {Q : Type} (w : ℕ) (emit : Q → List Bool → Q) (st : BitBuffer w × Q) (b : Bool) :
    BitBuffer w × Q :=
  let ys := st.1.val ++ [b]
  if h : ys.length < w then (⟨ys,h.le⟩,st.2) else (emptyBuf w,emit st.2 ys)

theorem short_fold {Q : Type} (w : ℕ) (emit : Q → List Bool → Q) (q : Q)
    (xs : List Bool) (h : xs.length < w) :
    xs.foldl (blockStep w emit) (emptyBuf w,q) = (⟨xs,h.le⟩,q) := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih =>
    simp only [List.length_append,List.length_singleton] at h
    rw [List.foldl_append,ih (by omega)]
    simp [blockStep,h]

theorem whole_fold {Q : Type} (w : ℕ) (hw : 0< w) (emit : Q → List Bool → Q) (q : Q)
    (xs : List Bool) (h : xs.length=w) :
    xs.foldl (blockStep w emit) (emptyBuf w,q) = (emptyBuf w,emit q xs) := by
  cases xs using List.reverseRecOn with
  | nil => simp at h; omega
  | append_singleton xs x _ =>
    simp only [List.length_append,List.length_singleton] at h
    rw [List.foldl_append,short_fold w emit q xs (by omega)]
    simp [blockStep,h]

theorem blocks_fold {Q : Type} (w : ℕ) (hw : 0< w) (emit : Q → List Bool → Q)
    (G : List (List Bool)) (h : ∀ g∈G, g.length=w) (q : Q) :
    G.flatten.foldl (blockStep w emit) (emptyBuf w,q) = (emptyBuf w,G.foldl emit q) := by
  induction G generalizing q with
  | nil => rfl
  | cons g G ih =>
    rw [List.flatten_cons,List.foldl_append,whole_fold w hw emit q g (h g (by simp))]
    exact ih (fun z hz => h z (by simp [hz])) _

theorem phi_fold {Q : Type} {L b : ℕ} (hb : 4≤ b) (x : List Bool) (hx : x.length=L)
    (emit : Q → ZMod (hashPrime b) → Q) (q : Q) :
    let w := hashQ b-1
    let d := hashBlocks L b
    let step := blockStep w (fun s ys => emit s (bitsVal ys))
    (List.replicate (d*w-L) false).foldl step (x.foldl step (emptyBuf w,q)) =
      (emptyBuf w,(hashPhi L b x).foldl emit q) := by
  let w := hashQ b-1
  let d := hashBlocks L b
  let X := x ++ List.replicate w false
  have hw : 0< w := by dsimp [w,hashQ]; omega
  have hd : d=(L+w-1)/w := rfl
  have hu : d*w ≤ L+w-1 := hd ▸ Nat.div_mul_le_self _ _
  have hlow : L ≤ d*w := by
    have hl := Nat.mod_lt (L+w-1) hw
    have he := Nat.mod_add_div (L+w-1) w
    rw [←hd,Nat.mul_comm w d] at he
    omega
  let G := (List.range d).map fun j => slice X (j*w) ((j+1)*w)
  have hG : ∀ g∈G,g.length=w := by
    intro g hg
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hg
    have he : (j+1)*w ≤ d*w := Nat.mul_le_mul_right w (List.mem_range.mp hj)
    dsimp [X,slice]
    simp only [List.length_take,List.length_drop,List.length_append,List.length_replicate,hx]
    rw [Nat.add_mul,one_mul] at *
    omega
  have cover (n : ℕ) : ((List.range n).map (fun j => slice X (j*w) ((j+1)*w))).flatten=X.take (n*w) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ,List.map_append,List.flatten_append,ih]
      simp only [List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil]
      unfold slice
      rw [←List.take_add,Nat.add_sub_of_le (Nat.mul_le_mul_right _ (show n≤ n+1 by omega))]
  have hflat : G.flatten=x++List.replicate (d*w-L) false := by
    rw [show G.flatten=X.take (d*w) from cover d]
    simp [X,List.take_append,hx,List.take_of_length_le (show x.length≤ d*w by omega),
      Nat.min_eq_left (show d*w-L≤ w by omega)]
  change (List.replicate (d*w-L) false).foldl _ (x.foldl _ _) = _
  rw [←List.foldl_append,←hflat,blocks_fold w hw _ G hG]
  congr 1
  have he : hashPhi L b x=G.map (fun ys => (bitsVal ys : ZMod (hashPrime b))) := by
    simp [hashPhi,G,w,d,X,List.map_map,Function.comp_def]
  rw [he]
  exact (List.foldl_map (l:=G) (f:=fun ys => (bitsVal ys : ZMod (hashPrime b))) (g:=emit) (init:=q)).symm

end ExactPatternStream.HashProof
end

/- Stage.HashReaderMachine -/
section
namespace ExactPatternStream.HashProof
open ExactPatternStream

theorem evaluator_of_seed_states {I Q A B : Type} [Nonempty I] [Fintype Q]
    (start : I→Q) (step : Q→A→Q) (out : Q→B) (n : ℕ) (hn : Fintype.card Q ≤ 2^n) :
    ∃ ev : Evaluator I A B, ev.bits=n ∧ ∀ s xs, ev.run s xs=out (xs.foldl step (start s)) := by
  classical
  letI : Nonempty Q := ⟨start (Classical.choice inferInstance)⟩
  obtain ⟨e : Q ↪ (Fin n → Bool)⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card Q ≤ Fintype.card (Fin n → Bool) by simpa using hn)
  let dec := Function.invFun e
  have inv (a : Q) : dec (e a) = a := Function.leftInverse_invFun e.injective a
  let ev : Evaluator I A B := ⟨n,fun i => e (start i),fun s x => e (step (dec s) x),fun s => out (dec s)⟩
  refine ⟨ev,rfl,?_⟩
  have aux (xs : List A) (s : Q) : xs.foldl ev.step (e s) = e (xs.foldl step s) := by
    induction xs generalizing s with
    | nil => rfl
    | cons x xs ih => simpa [ev,List.foldl_cons,inv] using ih (step s x)
  intro s xs
  change out (dec (xs.foldl ev.step (e _)))=_
  rw [aux,inv]

abbrev lemma92HashReaderMachine_Fld (b : ℕ) := ZMod (hashPrime b)
def lemma92HashReaderMachine_shift {F : Type} (q : F×F) (x : F) := (q.2,x)
abbrev lemma92HashReaderMachine_Stack {L b : ℕ} (s : HSeed L b) :=
  BitBuffer (hashQ b - 1) × RoundState (lemma92HashReaderMachine_Fld b) (lemma92HashReaderMachine_Fld b × lemma92HashReaderMachine_Fld b) (List.ofFn s).length
abbrev lemma92HashReaderMachine_Machine (L b : ℕ) := (s : HSeed L b) × lemma92HashReaderMachine_Stack s

noncomputable def lemma92HashReaderMachine_readBit {L b : ℕ} (s : HSeed L b) : lemma92HashReaderMachine_Stack s → Bool → lemma92HashReaderMachine_Stack s :=
  blockStep (hashQ b-1) (fun q ys => roundStep lemma92HashReaderMachine_shift (List.ofFn s) q (bitsVal ys : lemma92HashReaderMachine_Fld b))

noncomputable def lemma92HashReaderMachine_machineInit {L b : ℕ} (s : HSeed L b) : lemma92HashReaderMachine_Machine L b :=
  ⟨s,emptyBuf _,roundInit (0,0) _⟩
noncomputable def lemma92HashReaderMachine_machineStep {L b : ℕ} (z : lemma92HashReaderMachine_Machine L b) (a : Bool) : lemma92HashReaderMachine_Machine L b :=
  ⟨z.1,lemma92HashReaderMachine_readBit z.1 z.2 a⟩
noncomputable def lemma92HashReaderMachine_machineOut {L b : ℕ} (z : lemma92HashReaderMachine_Machine L b) : List Bool :=
  let st := (List.replicate (hashBlocks L b * (hashQ b-1)-L) false).foldl (lemma92HashReaderMachine_readBit z.1) z.2
  let c := roundOut lemma92HashReaderMachine_shift (List.ofFn z.1) st.2
  hashPsi b [c.1,c.2]

theorem lemma92HashReaderMachine_machine_correct {L b : ℕ} (hL : b< L) (hb : 4≤ b) (s : HSeed L b)
    (x : List Bool) (hx : x.length=L) :
    lemma92HashReaderMachine_machineOut (x.foldl lemma92HashReaderMachine_machineStep (lemma92HashReaderMachine_machineInit s))=hashEval L b s x := by
  have lift (ys : List Bool) (q : lemma92HashReaderMachine_Stack s) :
      ys.foldl lemma92HashReaderMachine_machineStep ⟨s,q⟩ = ⟨s,ys.foldl (lemma92HashReaderMachine_readBit s) q⟩ := by
    induction ys generalizing q with
    | nil => rfl
    | cons a ys ih => exact ih _
  rw [lemma92HashReaderMachine_machineInit,lift]
  dsimp only [lemma92HashReaderMachine_machineOut,lemma92HashReaderMachine_readBit]
  rw [phi_fold hb x hx (roundStep lemma92HashReaderMachine_shift (List.ofFn s)),projection_stream]
  have hd:=at_least_three_blocks hL hb
  have sz : (applyRounds (List.ofFn s) (hashPhi L b x)).length=2 := by
    rw [rounds_len,List.length_ofFn]
    simpa [hashRounds,Nat.not_le_of_gt hL,show ¬ b≤3 by omega,hashPhi] using rounds_reach (hashBlocks L b) (by omega)
  obtain ⟨a,c,hc⟩:=List.length_eq_two.mp sz
  simp [hashEval,Nat.not_le_of_gt hL,show ¬ b≤3 by omega,hc,lemma92HashReaderMachine_shift]

theorem lemma92HashReaderMachine_machine_card (L b : ℕ) :
    let D:=hashRounds L b
    let w:=hashQ b-1
    let p:=hashPrime b
    Fintype.card (lemma92HashReaderMachine_Machine L b) ≤
      (p*p)^D * ((w+1)*2^w) * ((p*(p+1)+1)^D * (p*p)) := by
  classical
  dsimp only
  have hs (s : HSeed L b) : Fintype.card (lemma92HashReaderMachine_Stack s) =
      Fintype.card (BitBuffer (hashQ b-1)) *
        (((hashPrime b)*(hashPrime b+1)+1)^(hashRounds L b) * (hashPrime b*hashPrime b)) := by
    rw [Fintype.card_prod,round_card,List.length_ofFn,Fintype.card_prod,ZMod.card]
  change Fintype.card (Sigma _) ≤ _
  rw [Fintype.card_sigma]
  simp_rw [hs]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_prod,ZMod.card,Nat.cast_id]
  rw [←Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_left
  exact buffer_card _

theorem evaluator_main {L b : ℕ} (hL : b< L) (hb : 4≤ b) (n : ℕ)
    (hn : let D:=hashRounds L b; let w:=hashQ b-1; let p:=hashPrime b
      (p*p)^D * ((w+1)*2^w) * ((p*(p+1)+1)^D * (p*p)) ≤ 2^n) :
    ∃ ev : Evaluator (HSeed L b) Bool (List Bool), ev.bits=n ∧
      ∀ s x,x.length=L → ev.run s x=hashEval L b s x := by
  obtain ⟨ev,hb',he⟩ := evaluator_of_seed_states (lemma92HashReaderMachine_machineInit (L:=L) (b:=b))
    lemma92HashReaderMachine_machineStep lemma92HashReaderMachine_machineOut n ((lemma92HashReaderMachine_machine_card L b).trans hn)
  exact ⟨ev,hb',fun s x hx => (he s x).trans (lemma92HashReaderMachine_machine_correct hL hb s x hx)⟩

theorem evaluator_short {L b : ℕ} (hL : L≤ b) :
    ∃ ev : Evaluator (HSeed L b) Bool (List Bool), ev.bits=2*b ∧
      ∀ s x,x.length=L → ev.run s x=hashEval L b s x := by
  let step (ys : BitBuffer b) (a : Bool) : BitBuffer b :=
    ⟨(ys.val++[a]).take b,List.length_take_le ..⟩
  let out (ys : BitBuffer b) := ys.val ++ List.replicate (b-L) false
  have cap : Fintype.card (BitBuffer b) ≤ 2^(2*b) := by
    have h : b+1 ≤ 2^b := Nat.lt_two_pow_self
    calc
      _ ≤ (b+1)*2^b := buffer_card _
      _ ≤ 2^b*2^b := by gcongr
      _ = _ := by rw [←pow_add]; congr 1; omega
  obtain ⟨ev,he,h⟩:=evaluator_of_seed_states (fun _ : HSeed L b => emptyBuf b) step out (2*b) cap
  refine ⟨ev,he,?_⟩
  have fold (x : List Bool) (hx : x.length ≤ b) : x.foldl step (emptyBuf b)=⟨x,hx⟩ := by
    induction x using List.reverseRecOn with
    | nil => rfl
    | append_singleton xs z ih =>
      have hxs : xs.length≤ b := (show xs.length≤(xs++[z]).length by simp).trans hx
      rw [List.foldl_append,ih hxs]
      apply Subtype.ext
      exact List.take_of_length_le hx
  intro s x hx
  rw [h,fold x (by omega)]
  simp [out,hashEval,hL]

theorem evaluator_constant {L b : ℕ} (hL : b< L) (hb : b≤3) :
    ∃ ev : Evaluator (HSeed L b) Bool (List Bool), ev.bits=0 ∧
      ∀ s x,x.length=L → ev.run s x=hashEval L b s x := by
  let ev : Evaluator (HSeed L b) Bool (List Bool) := ⟨0,fun _ _ => false,fun st _ => st,fun _ => List.replicate b false⟩
  exact ⟨ev,rfl,fun _ _ _ => by simp [ev,Evaluator.run,hashEval,Nat.not_le_of_gt hL,hb]⟩

end ExactPatternStream.HashProof
end

/- Stage.HashReaderBounds -/
section
namespace ExactPatternStream.HashProof
open ExactPatternStream

theorem seed_and_evaluator (L b : ℕ) :
    let B := (170:ℝ)*b*Real.logb 2 (2+(L:ℝ)/b)
    Real.logb 2 (Fintype.card (HSeed L b) : ℝ) ≤ B ∧
      ∃ ev : Evaluator (HSeed L b) Bool (List Bool), (ev.bits:ℝ)≤ B ∧
        ∀ s x,x.length=L → ev.run s x=hashEval L b s x := by
  let v:=Real.logb 2 (2+(L:ℝ)/b)
  have hv : 1≤ v := by
    calc
      1 = Real.logb 2 2 := by norm_num [Real.logb]
      _ ≤ _ := Real.logb_le_logb_of_le (by norm_num) (by norm_num)
        (le_add_of_nonneg_right (by positivity))
  have B0 : 0 ≤ 170*(b:ℝ)*v := by
    have : 0≤ v := by linarith
    positivity
  have singleton (h : L≤ b ∨ b≤3) : Real.logb 2 (Fintype.card (HSeed L b) : ℝ)≤170*b*v := by
    simpa [HSeed,Fintype.card_fun,hashRounds,h] using B0
  by_cases hl : L≤ b
  · obtain ⟨ev,he,ok⟩:=evaluator_short hl
    refine ⟨singleton (Or.inl hl),ev,?_,ok⟩
    rw [he]; push_cast
    exact (show 2*(b:ℝ)≤170*b*1 by nlinarith [Nat.cast_nonneg (α:=ℝ) b]).trans
      (mul_le_mul_of_nonneg_left hv (by positivity))
  have hL : b< L := by omega
  by_cases hs : b≤3
  · obtain ⟨ev,he,ok⟩:=evaluator_constant hL hs
    exact ⟨singleton (Or.inr hs),ev,by simpa [he] using B0,ok⟩
  have hb : 4≤ b := by omega
  let D:=hashRounds L b
  let w:=hashQ b-1
  let p:=hashPrime b
  let n:=10*b*(D+1)
  have hp : 0< p := (hashPrime_prime b).pos
  have hc := projection_state_card_le L b hb
  have cap : Fintype.card (HSeed L b) ≤ 2^n := by
    have so : (p*p)^D≤(p*p)^D*((w+1)*2^w)*((p*(p+1)+1)^D*(p*p)) :=
      (Nat.le_mul_of_pos_right _ (by positivity)).trans (Nat.le_mul_of_pos_right _ (by positivity))
    simpa [HSeed,Fintype.card_fun,D,p] using so.trans hc
  have logn : Real.logb 2 (Fintype.card (HSeed L b) : ℝ)≤ n := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
      (by exact_mod_cast (Fintype.card_pos : 0< Fintype.card (HSeed L b)))
      (show (Fintype.card (HSeed L b):ℝ) ≤ (2:ℝ)^n by exact_mod_cast cap)
    simpa [Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)] using h
  obtain ⟨ev,he,ok⟩:=evaluator_main hL hb n hc
  exact ⟨logn.trans (projection_bits_le hL hb),ev,by simpa [he,n,D] using projection_bits_le hL hb,ok⟩

end ExactPatternStream.HashProof
end

/- Stage.RejectionSampler -/
section
namespace ExactPatternStream.ImplementationProof
open MeasureTheory
open scoped ENNReal

def stopWord {w : ℕ} (A E : Set (BitVec w)) (t : ℕ) : Set (ℕ→BitVec w) :=
  {ω | (∀ j< t,ω j∉A) ∧ ω t∈E}

theorem lemma92RejectionSampler_stop_cylinder {w : ℕ} (A E : Set (BitVec w)) (t : ℕ) :
    stopWord A E t=Set.pi (Finset.range (t+1) : Set ℕ) (fun j => if j=t then E else Aᶜ) := by
  ext ω
  constructor
  · rintro ⟨reject,accept⟩ j hj
    have h : j< t+1:=Finset.mem_range.mp hj
    change ω j∈(if j=t then E else Aᶜ)
    split_ifs with eqn
    · simpa [eqn] using accept
    · exact reject j (by omega)
  · intro h
    refine ⟨fun j hj => ?_,?_⟩
    · have h':=h j (Finset.mem_range.mpr (by omega)); simpa [show j≠t by omega] using h'
    · simpa using h t (Finset.mem_range.mpr (by omega))

theorem stopWord_measurable {w : ℕ} (A E : Set (BitVec w)) (t : ℕ) :
    MeasurableSet (stopWord A E t) := by
  rw [lemma92RejectionSampler_stop_cylinder]
  apply MeasurableSet.pi (Finset.countable_toSet _)
  intro i _; exact MeasurableSet.of_discrete

theorem lemma92RejectionSampler_stopWord_mass {w : ℕ} (A E : Set (BitVec w)) (t : ℕ) :
    let μ:=(PMF.uniformOfFintype (BitVec w)).toMeasure
    DynBrooks.coinMeasure w (stopWord A E t)=(μ Aᶜ)^t*μ E := by
  let μ:=(PMF.uniformOfFintype (BitVec w)).toMeasure
  rw [lemma92RejectionSampler_stop_cylinder,DynBrooks.coinMeasure,Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete)]
  rw [Finset.prod_range_succ,if_pos rfl]
  congr 1
  calc
    _ = ∏ _j∈Finset.range t, μ Aᶜ := Finset.prod_congr rfl (fun j hj => by rw [if_neg (Nat.ne_of_lt (Finset.mem_range.mp hj))])
    _ = _ := by rw [Finset.prod_const,Finset.card_range]

theorem rejection_mass {w : ℕ} (A E : Set (BitVec w)) (sub : E⊆A) :
    let μ:=(PMF.uniformOfFintype (BitVec w)).toMeasure
    MeasurableSet (⋃ t, stopWord A E t) ∧
      DynBrooks.coinMeasure w (⋃ t, stopWord A E t) = μ E / μ A := by
  let μ:=(PMF.uniformOfFintype (BitVec w)).toMeasure
  refine ⟨MeasurableSet.iUnion (stopWord_measurable A E),?_⟩
  have disj : Pairwise (fun i j => Disjoint (stopWord A E i) (stopWord A E j)) := by
    intro i j ne; apply Set.disjoint_left.mpr
    intro ω hi hj
    rcases lt_or_gt_of_ne ne with h|h
    · exact hj.1 i h (sub hi.2)
    · exact hi.1 j h (sub hj.2)
  rw [measure_iUnion disj (stopWord_measurable A E)]
  simp_rw [lemma92RejectionSampler_stopWord_mass]
  change ∑' i : ℕ, (μ Aᶜ)^i*μ E=μ E/μ A
  rw [ENNReal.tsum_mul_right,ENNReal.tsum_geometric,prob_compl_eq_one_sub (MeasurableSet.of_discrete : MeasurableSet A),
    ENNReal.sub_sub_cancel (by simp) (prob_le_one : μ A≤1),div_eq_mul_inv,mul_comm]

end ExactPatternStream.ImplementationProof
end

/- Stage.FreshTape -/
section
namespace ExactPatternStream.ImplementationProof
open MeasureTheory
open scoped ENNReal

abbrev Tape (w : ℕ) := ℕ→BitVec w
def afterWords {w : ℕ} (k : ℕ) (ω : Tape w) : Tape w := fun j => ω (k+j)

theorem afterWords_measurable {w : ℕ} (k : ℕ) : Measurable (@afterWords w k) :=
  measurable_pi_lambda _ (fun _ => measurable_pi_apply _)

def lemma92FreshTape_pick (k i : ℕ) : Bool×ℕ := if i< k then (false,i) else (true,i-k)

theorem lemma92FreshTape_pick_inj (k : ℕ) : Function.Injective (lemma92FreshTape_pick k) := by
  intro i j hh; unfold lemma92FreshTape_pick at hh
  split_ifs at hh <;> simp_all <;> omega

def lemma92FreshTape_splice {w : ℕ} (k : ℕ) (s : Bool→Tape w) : Tape w := fun j => s (lemma92FreshTape_pick k j).1 (lemma92FreshTape_pick k j).2

theorem lemma92FreshTape_splice_law (w k : ℕ) :
    (Measure.infinitePi (fun _ : Bool => DynBrooks.coinMeasure w)).map (lemma92FreshTape_splice k)=DynBrooks.coinMeasure w := by
  let μ:=(PMF.uniformOfFintype (BitVec w)).toMeasure
  let f (s : Bool×ℕ→BitVec w) : Tape w:= fun j => s (lemma92FreshTape_pick k j)
  let e:=MeasurableEquiv.curry Bool ℕ (BitVec w)
  have eqn : lemma92FreshTape_splice k=f ∘ e.symm := rfl
  rw [eqn,←Measure.map_map (measurable_pi_lambda _ (fun _ => measurable_pi_apply _)) e.symm.measurable]
  change ((Measure.infinitePi (fun _ : Bool => Measure.infinitePi (fun _ : ℕ => μ))).map e.symm).map f=_
  rw [Measure.infinitePi_map_curry_symm]
  exact Measure.map_infinitePi_infinitePi_of_inj (lemma92FreshTape_pick_inj k)

theorem stop_tail {w : ℕ} (A E : Set (BitVec w)) (t : ℕ) (U : Set (Tape w)) (hU : MeasurableSet U) :
    let μ:=DynBrooks.coinMeasure w
    μ (stopWord A E t ∩ afterWords (t+1) ⁻¹' U)=μ (stopWord A E t)*μ U := by
  let μ:=DynBrooks.coinMeasure w
  letI : IsProbabilityMeasure μ := by unfold μ DynBrooks.coinMeasure; infer_instance
  let D:=stopWord A E t
  let e:=@lemma92FreshTape_splice w (t+1)
  have hme : Measurable e:=measurable_pi_lambda _ (fun j => (measurable_pi_apply _).comp (measurable_pi_apply _))
  have ht (s : Bool→Tape w) : afterWords (t+1) (e s)=s true := by
    funext j; simp [afterWords,e,lemma92FreshTape_splice,lemma92FreshTape_pick,show ¬t+1+j< t+1 by omega]
  have pre (s : Bool→Tape w) : e s∈D ↔ s false∈D := by
    have h (j : ℕ) (hj : j≤ t) : e s j=s false j := by simp [e,lemma92FreshTape_splice,lemma92FreshTape_pick,show j< t+1 by omega]
    change ((∀ j< t,e s j∉A) ∧ e s t∈E) ↔ _
    simp only [h t le_rfl]
    exact and_congr_left (fun _ => forall_congr' (fun j => forall_congr' (fun hj => by rw [h j hj.le])))
  let Z (b : Bool) : Set (Tape w):=if b then U else D
  have sets : e ⁻¹' (D ∩ afterWords (t+1) ⁻¹' U)=Set.pi (↑(Finset.univ : Finset Bool) : Set Bool) Z := by
    ext s
    change (e s∈D ∧ afterWords (t+1) (e s)∈U) ↔ ∀ b∈(↑(Finset.univ : Finset Bool) : Set Bool),s b∈Z b
    simp [ht,pre,Z,Bool.forall_bool]
  have hm : MeasurableSet (D ∩ afterWords (t+1) ⁻¹' U) := (stopWord_measurable A E t).inter ((afterWords_measurable _ ) hU)
  change μ _=μ D*μ U
  calc
    _ = (Measure.infinitePi (fun _ : Bool => μ)).map e (D ∩ afterWords (t+1) ⁻¹' U) := by rw [lemma92FreshTape_splice_law]
    _ = _ := by
      rw [Measure.map_apply hme hm,sets,Measure.infinitePi_pi]
      · simp [Z,Fintype.prod_bool,mul_comm]
      · intro b _; cases b <;> first | exact hU | exact stopWord_measurable A E t

end ExactPatternStream.ImplementationProof
end

/- Stage.FirstAccepted -/
section
namespace ExactPatternStream.ImplementationProof
open MeasureTheory
open scoped ENNReal

open Classical in
noncomputable def firstAccepted {w : ℕ} (A : Set (BitVec w)) (ω : ℕ→BitVec w) : Option (BitVec w) :=
  if h : ∃ j,ω j∈A then some (ω (Nat.find h)) else none

theorem accepted_preimage {w : ℕ} (A E : Set (BitVec w)) (hE : E⊆A) :
    {ω | ∃ x∈E,firstAccepted A ω=some x}=⋃ t,stopWord A E t := by
  classical
  ext ω
  constructor
  · rintro ⟨x,hx,hit⟩
    unfold firstAccepted at hit
    split at hit
    · rename_i h
      refine Set.mem_iUnion.mpr ⟨Nat.find h,fun j hj => Nat.find_min h hj,?_⟩
      simpa [Option.some.inj hit] using hx
    · contradiction
  · intro h
    obtain ⟨j,early,ok⟩:=Set.mem_iUnion.mp h
    have ex : ∃ t,ω t∈A := ⟨j,hE ok⟩
    have eqn : Nat.find ex=j := le_antisymm (Nat.find_min' ex (hE ok)) (by
      by_contra! small; exact early _ small (Nat.find_spec ex))
    exact ⟨ω j,ok,by simp [firstAccepted,ex,eqn]⟩

theorem accepted_law {w : ℕ} (A E : Set (BitVec w)) (hE : E⊆A) :
    let μ:=(PMF.uniformOfFintype (BitVec w)).toMeasure
    let B:={ω | ∃ x∈E,firstAccepted A ω=some x}
    MeasurableSet B ∧ DynBrooks.coinMeasure w B=μ E/μ A := by
  dsimp only
  rw [accepted_preimage A E hE]
  exact rejection_mass A E hE

end ExactPatternStream.ImplementationProof
end

/- Stage.RestartSampler -/
section
namespace ExactPatternStream.ImplementationProof
open MeasureTheory
open scoped ENNReal

theorem restart_law {w : ℕ} (A E : Set (BitVec w)) (sub : E⊆A) (U : Set (Tape w)) (hU : MeasurableSet U) :
    let μ:=DynBrooks.coinMeasure w
    let B:=⋃ t, stopWord A E t ∩ afterWords (t+1) ⁻¹' U
    MeasurableSet B ∧ μ B=μ {ω | ∃ x∈E,firstAccepted A ω=some x} * μ U := by
  let μ:=DynBrooks.coinMeasure w
  let D:=stopWord A E
  have disj : Pairwise (fun i j => Disjoint (D i) (D j)) := by
    intro i j ne
    apply Set.disjoint_left.mpr
    intro ω hi hj
    rcases lt_or_gt_of_ne ne with h|h
    · exact hj.1 i h (sub hi.2)
    · exact hi.1 j h (sub hj.2)
  have meas (t : ℕ) : MeasurableSet (D t ∩ afterWords (t+1) ⁻¹' U) :=
    (stopWord_measurable A E t).inter ((afterWords_measurable _) hU)
  refine ⟨MeasurableSet.iUnion meas,?_⟩
  rw [measure_iUnion (fun i j hij => (disj hij).mono Set.inter_subset_left Set.inter_subset_left) meas,
    accepted_preimage A E sub,measure_iUnion disj (stopWord_measurable A E),←ENNReal.tsum_mul_right]
  exact tsum_congr (fun t => stop_tail A E t U hU)

end ExactPatternStream.ImplementationProof
end

/- Stage.SeedVectorCore -/
section
namespace ExactPatternStream.ImplementationProof
open MeasureTheory
open scoped ENNReal

def readEvent {w : ℕ} {S : Type*} (read : Tape w → Option (S × ℕ)) (x : S)
    (U : Set (Tape w)) : Set (Tape w) :=
  {ω | ∃ k, read ω = some (x,k) ∧ afterWords k ω ∈ U}

structure TapeDraw (w : ℕ) (S : Type*) [Fintype S] where
  read : Tape w → Option (S × ℕ)
  law : ∀ x U, MeasurableSet U → MeasurableSet (readEvent read x U) ∧
    DynBrooks.coinMeasure w (readEvent read x U) =
      (Fintype.card S : ℝ≥0∞)⁻¹ * DynBrooks.coinMeasure w U

namespace TapeDraw
universe u
variable {w : ℕ} {S T : Type u} [Fintype S] [Fintype T]

def prodRead (a : TapeDraw w S) (b : TapeDraw w T) (ω : Tape w) : Option ((S × T) × ℕ) := do
  let (x,k) ← a.read ω
  let (y,l) ← b.read (afterWords k ω)
  return ((x,y),k+l)

theorem lemma92SeedVectorCore_prod_event (a : TapeDraw w S) (b : TapeDraw w T) (x : S) (y : T)
    (U : Set (Tape w)) :
    readEvent (prodRead a b) (x,y) U = readEvent a.read x (readEvent b.read y U) := by
  ext ω
  have shift (k l : ℕ) : afterWords l (afterWords k ω) = afterWords (k+l) ω := by
    ext j; simp [afterWords,Nat.add_assoc]
  obtain h | ⟨⟨s,k⟩,h⟩ := Option.eq_none_or_eq_some (a.read ω)
  · simp [readEvent,prodRead,h]
  obtain g | ⟨⟨t,l⟩,g⟩ := Option.eq_none_or_eq_some (b.read (afterWords k ω))
  · simp [readEvent,prodRead,h,g]
  · simp [readEvent,prodRead,h,g,shift,and_assoc]

def prod (a : TapeDraw w S) (b : TapeDraw w T) : TapeDraw w (S × T) where
  read := prodRead a b
  law := by
    rintro ⟨x,y⟩ U hU
    rw [lemma92SeedVectorCore_prod_event]
    obtain ⟨hy,py⟩ := b.law y U hU
    obtain ⟨hx,px⟩ := a.law x _ hy
    refine ⟨hx,?_⟩
    rw [px,py,Fintype.card_prod,Nat.cast_mul,ENNReal.mul_inv]
    · ac_rfl
    all_goals simp

def recode (a : TapeDraw w S) (e : S ≃ T) : TapeDraw w T where
  read ω := (a.read ω).map (fun (s,k) => (e s,k))
  law := by
    intro t U hU
    have eqn : readEvent (fun ω => (a.read ω).map (fun (s,k) => (e s,k))) t U =
        readEvent a.read (e.symm t) U := by
      ext ω
      obtain h | ⟨⟨s,k⟩,h⟩ := Option.eq_none_or_eq_some (a.read ω)
      · simp [readEvent,h]
      · simp [readEvent,h,←e.eq_symm_apply]
    rw [eqn,←Fintype.card_congr e]
    exact a.law _ U hU

def unique (S : Type*) [Fintype S] [Unique S] : TapeDraw w S where
  read _ := some (default,0)
  law := by
    intro s U hU
    have same : readEvent (fun _ => some (default,0)) s U = U := by
      ext ω
      have zero : afterWords 0 ω = ω := by ext i; simp [afterWords]
      simp [readEvent,Subsingleton.elim default s,zero]
    rw [same,Fintype.card_unique]
    simpa using hU

noncomputable def vector (a : TapeDraw w S) : (n : ℕ) → TapeDraw w (Fin n → S)
  | 0 => unique _
  | n+1 => ((a.prod (a.vector n))).recode (Fin.consEquiv (fun _ => S))

end TapeDraw
end ExactPatternStream.ImplementationProof
end

/- Stage.SamplerRAM -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof

def sampleWord : Program := [.coin 3,.udiv 4 3 1,.sub 4 4 2,.bltz 4 5,.jmp 0,.read 5]

def afterAttempt {w : ℕ} (c : Config w) (x : BitVec w) (pc : ℕ) : Config w :=
  { ((c.assign 3 x).assign 4 ((x/c.mem 1)-1)) with pc:=pc,coinPos:=c.coinPos+1 }

end ExactPatternStream.ImplementationProof
end

/- Stage.FieldSampler -/
section
namespace ExactPatternStream.ImplementationProof
open MeasureTheory DynBrooks MachineProof
open scoped ENNReal

def fieldWord (p w : ℕ) [NeZero p] (fit : p≤2^w) : ZMod p ↪ BitVec w where
  toFun z:=BitVec.ofNat w z.val
  inj' := by
    intro x y eqn
    apply ZMod.val_injective p
    simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt ((ZMod.val_lt x).trans_le fit),
      Nat.mod_eq_of_lt ((ZMod.val_lt y).trans_le fit)] using congrArg BitVec.toNat eqn

end ExactPatternStream.ImplementationProof
end

/- Stage.SeedVector -/
section
namespace ExactPatternStream.ImplementationProof
open MeasureTheory
open scoped ENNReal
namespace TapeDraw

open Classical in
noncomputable def readWord {S : Type*} [Inhabited S] {w : ℕ} (e : S ↪ BitVec w)
    (ω : Tape w) : Option (S × ℕ) :=
  if h : ∃ j, ω j ∈ Set.range e then
    some (Function.invFun e (ω (Nat.find h)), Nat.find h + 1)
  else none

theorem readWord_iff {S : Type*} [Inhabited S] {w : ℕ} (e : S ↪ BitVec w)
    (ω : Tape w) (x : S) (k : ℕ) :
    readWord e ω = some (x,k) ↔ ∃ t, k = t+1 ∧ ω ∈ stopWord (Set.range e) {e x} t := by
  classical
  constructor
  · unfold readWord
    split
    · rename_i ex
      intro h
      obtain ⟨a,ha⟩ := Nat.find_spec ex
      have eqn : (a,Nat.find ex+1)=(x,k) := by
        simpa only [←ha,Function.leftInverse_invFun e.injective a] using Option.some.inj h
      exact ⟨Nat.find ex,(congrArg Prod.snd eqn).symm,fun j hj => Nat.find_min ex hj,
        ha.symm.trans (congrArg e (congrArg Prod.fst eqn))⟩
    · simp
  · rintro ⟨t,rfl,early,yes⟩
    change ω t=e x at yes
    have ex : ∃ j, ω j ∈ Set.range e := ⟨t,x,yes.symm⟩
    have first : Nat.find ex=t := le_antisymm (Nat.find_min' ex ⟨x,yes.symm⟩) (by
      by_contra! lt; exact early _ lt (Nat.find_spec ex))
    unfold readWord
    rw [dif_pos ex,first,yes,Function.leftInverse_invFun e.injective x]

noncomputable def word {S : Type*} [Fintype S] [Inhabited S] {w : ℕ}
    (e : S ↪ BitVec w) : TapeDraw w S where
  read := readWord e
  law := by
    classical
    intro x U hU
    let A:=Set.range e
    have sub : {e x} ⊆ A := Set.singleton_subset_iff.mpr ⟨x,rfl⟩
    have ev : readEvent (readWord e) x U = ⋃ t, stopWord A {e x} t ∩ afterWords (t+1) ⁻¹' U := by
      ext ω
      constructor
      · rintro ⟨k,done,tail⟩
        obtain ⟨t,rfl,first⟩ := (readWord_iff e ω x k).mp done
        exact Set.mem_iUnion.mpr ⟨t,first,tail⟩
      · intro h
        obtain ⟨t,first,tail⟩:=Set.mem_iUnion.mp h
        exact ⟨t+1,(readWord_iff e ω x _).mpr ⟨t,rfl,first⟩,tail⟩
    obtain ⟨meas,law⟩ := restart_law A {e x} sub U hU
    rw [ev]
    refine ⟨meas,?_⟩
    rw [law,(accepted_law A {e x} sub).2,
      PMF.toMeasure_uniformOfFintype_apply _ MeasurableSet.of_discrete,
      PMF.toMeasure_uniformOfFintype_apply _ MeasurableSet.of_discrete]
    have cardA : Fintype.card A=Fintype.card S := (Fintype.card_congr (Equiv.ofInjective e e.injective)).symm
    have wordNZ : (Fintype.card (BitVec w):ℝ≥0∞)≠0 := by exact_mod_cast (Fintype.card_pos : 0< Fintype.card (BitVec w)).ne'
    have sizeNZ : (Fintype.card S:ℝ≥0∞)≠0 := by exact_mod_cast (Fintype.card_pos : 0< Fintype.card S).ne'
    congr 1
    rw [cardA,Fintype.card_unique]
    push_cast
    apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.div_ne_top (ENNReal.div_ne_top (by simp) wordNZ) (ENNReal.div_ne_zero.mpr ⟨sizeNZ,by simp⟩)) (by simp [sizeNZ])).mp
    simp only [ENNReal.toReal_div,ENNReal.toReal_inv,ENNReal.toReal_natCast,ENNReal.toReal_one]
    field_simp

end TapeDraw
end ExactPatternStream.ImplementationProof

namespace ExactPatternStream.ImplementationProof
open MeasureTheory
open scoped ENNReal
namespace TapeDraw
variable {w : ℕ} {S : Type*} [Fintype S] [Inhabited S]

def successes (a : TapeDraw w S) (E : Set S) : Set (Tape w) :=
  ⋃ x : E, readEvent a.read x.val Set.univ

omit [Inhabited S] in
theorem mem_successes (a : TapeDraw w S) (E : Set S) (ω : Tape w) :
    ω ∈ a.successes E ↔ ∃ x ∈ E, ∃ k, a.read ω = some (x,k) := by
  simp [successes,readEvent]

theorem successes_law (a : TapeDraw w S) (E : Set S) :
    MeasurableSet (a.successes E) ∧ DynBrooks.coinMeasure w (a.successes E)=
      ENNReal.ofReal (unifProb (fun x => x∈E)) := by
  classical
  let : IsProbabilityMeasure (DynBrooks.coinMeasure w) := by unfold DynBrooks.coinMeasure; infer_instance
  have meas (x : E) := (a.law x.val Set.univ MeasurableSet.univ).1
  have disj : Pairwise (fun x y : E => Disjoint (readEvent a.read x.val Set.univ)
        (readEvent a.read y.val Set.univ)) := by
    intro x y h
    apply Set.disjoint_left.mpr
    rintro ω ⟨k,eqx,_⟩ ⟨l,eqy,_⟩
    exact h (Subtype.ext (congrArg Prod.fst (Option.some.inj (eqx.symm.trans eqy))))
  refine ⟨MeasurableSet.iUnion meas,?_⟩
  unfold successes
  rw [measure_iUnion disj meas,tsum_fintype]
  simp_rw [(a.law _ _ MeasurableSet.univ).2,measure_univ,mul_one]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have pos : (0:ℝ)< Fintype.card S := by exact_mod_cast Fintype.card_pos
  rw [unifProb,ENNReal.ofReal_div_of_pos pos,ENNReal.ofReal_natCast,ENNReal.ofReal_natCast,
      Fintype.card_subtype,div_eq_mul_inv]

def value (a : TapeDraw w S) (ω : Tape w) : S := ((a.read ω).map Prod.fst).getD default

end TapeDraw
end ExactPatternStream.ImplementationProof

namespace ExactPatternStream.ImplementationProof.TapeDraw

variable {w : ℕ} {S : Type*} [Fintype S]

end ExactPatternStream.ImplementationProof.TapeDraw

namespace ExactPatternStream.ImplementationProof
open MainProof

end ExactPatternStream.ImplementationProof

namespace ExactPatternStream.ImplementationProof
open MeasureTheory
open scoped ENNReal

end ExactPatternStream.ImplementationProof
end

/- Stage.SeedVectorInline -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof

def fieldCode (base : ℕ) : Program :=
  [.coin 3,.udiv 4 3 1,.sub 4 4 2,.bltz 4 (base+5),.jmp base]

def HasFieldCode (P : Program) (base : ℕ) : Prop :=
  ∀ i<5, P[base+i]?=(fieldCode base)[i]?

end ExactPatternStream.ImplementationProof
end

/- Stage.SeedRow -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof

noncomputable abbrev fieldPair (p w : ℕ) [NeZero p] (fit : p≤2^w) :
    TapeDraw w (ZMod p × ZMod p) :=
  let one:=TapeDraw.word (fieldWord p w fit)
  one.prod one

structure HasPairCode (P : Program) (b : ℕ) : Prop where
  first : HasFieldCode P b
  save : P[b+5]?=some (.add 12 3 11)
  second : HasFieldCode P (b+6)

end ExactPatternStream.ImplementationProof

namespace ExactPatternStream.ImplementationProof.SeedRow

def digit {p : ℕ} (xy : ZMod p × ZMod p) := xy.2.val*p+xy.1.val

structure Packed where
  addr : ℕ
  used : ℕ
  value : ℕ
  mem : ℕ→ℕ

def Packed.push (s : Packed) (g radix d : ℕ) : Packed :=
  let val:=s.value*radix+d
  let mem:=Function.update s.mem s.addr val
  if s.used+1=g then ⟨s.addr+1,0,0,mem⟩ else ⟨s.addr,s.used+1,val,mem⟩

end ExactPatternStream.ImplementationProof.SeedRow

namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof

def code : Program :=
  [.sub 17 5 2,.bltz 17 31,
   .coin 3,.udiv 4 3 1,.sub 4 4 2,.bltz 4 7,.jmp 2,
   .add 12 3 11,
   .coin 3,.udiv 4 3 1,.sub 4 4 2,.bltz 4 13,.jmp 8,
   .sub 17 6 2,.bltz 17 29,
   .mul 15 3 1,.add 15 15 12,.mul 10 10 16,.add 10 10 15,.store 7 10,
   .sub 6 6 2,.sub 8 8 2,
   .sub 17 8 2,.bltz 17 25,.jmp 29,
   .add 7 7 2,.add 8 9 11,.add 10 11 11,.jmp 29,
   .sub 5 5 2,.jmp 0,.halt]

structure View {w : ℕ} (c : Config w) (p g n keep : ℕ) (s : Packed) : Prop where
  modulus : (c.mem 1).toNat=p
  unit : c.mem 2=1
  todo : (c.mem 5).toNat=n
  save : (c.mem 6).toNat=keep
  addr : (c.mem 7).toNat=s.addr
  left : (c.mem 8).toNat=g-s.used
  group : (c.mem 9).toNat=g
  active : (c.mem 10).toNat=s.value
  zero : c.mem 11=0
  radix : (c.mem 16).toNat=p*p
  heap : ∀ a, 18≤ a → (c.mem a).toNat=s.mem a

def tested {w : ℕ} (c : Config w) (r target : ℕ) : Config w :=
  {c.assign 17 (c.mem r-c.mem 2) with pc:=target}

def decremented {w : ℕ} (c : Config w) : Config w := {c.assign 5 (c.mem 5-c.mem 2) with pc:=0}

end ExactPatternStream.ImplementationProof.SeedRow

namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof

def mid (s : Packed) (R d : ℕ) : Packed :=
  let v:=s.value*R+d
  ⟨s.addr,s.used+1,v,Function.update s.mem s.addr v⟩

def committed {w : ℕ} (c : Config w) : Config w :=
  let d := c.mem 3*c.mem 1+c.mem 12
  let v := c.mem 10*c.mem 16+d
  let ptr := (c.mem 7).toNat
  {c with
    pc:=22
    mem:=Function.update (Function.update (Function.update (Function.update (Function.update
      c.mem 15 d) 10 v) ptr v) 6 (c.mem 6-c.mem 2)) 8 (c.mem 8-c.mem 2)
    written:=insert 8 (insert 6 (insert ptr (insert 10 (insert 15 c.written))))}

def reset {w : ℕ} (c : Config w) (target : ℕ) : Config w :=
  { ((c.assign 7 (c.mem 7+c.mem 2)).assign 8 (c.mem 9+c.mem 11)).assign 10 (c.mem 11+c.mem 11) with pc:=target }

end ExactPatternStream.ImplementationProof.SeedRow

namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof MeasureTheory
open scoped ENNReal

def advance (s : Packed) (k g R d : ℕ) := if k=0 then s else s.push g R d

def kept {p : ℕ} (s : Packed) (g k : ℕ) (xs : List (ZMod p×ZMod p)) :=
  (xs.take k).foldl (fun st xy => st.push g (p*p) (digit xy)) s

def initial {w : ℕ} (base : ℕ) (c : Config w) : Packed :=
  ⟨base,0,0,fun a => (c.mem a).toNat⟩

end ExactPatternStream.ImplementationProof.SeedRow

namespace ExactPatternStream.ImplementationProof.SeedRow

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SplitPackedCharge -/
section
namespace ExactPatternStream.PackedRAM
open DynBrooks

def packedArea (base bits w : ℕ) : Finset ℕ :=
  (Finset.range ((bits+w-1)/w)).image (base+·)

end ExactPatternStream.PackedRAM
end

/- Stage.PackedArena -/
section
namespace ExactPatternStream.PackedRAM
open DynBrooks

def recordsBaseAfterSeeds (base pairs group : ℕ) : ℕ := base+pairs/group+1

def guardedRecordArea (base bits w : ℕ) : Finset ℕ :=
  packedArea base (bits+2*w) w

end ExactPatternStream.PackedRAM
end

/- Stage.PromotionStateLayout -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof HashProof SeedRow

def trainedCounts (B : List Level) (j : ℕ) : ℕ := (lvl B j).c

def trainedPayloadStart (σ m n : ℕ) (B : List Level) (j : ℕ) : ℕ :=
  startBit (countRecordBits σ m n (trainedCounts B)) j+(countHeader (trainedCounts B j)).length

def trainedHeapBits (σ m n : ℕ) (B : List Level) (height : ℕ) : ℕ :=
  startBit (countRecordBits σ m n (trainedCounts B)) height

noncomputable def trainedScanPayload {σ m : ℕ} (seed : Seeds σ m) (w j count tail : ℕ) (u v : Label) : List Bool :=
  let keyLen:=(count+2)*levelBits σ m j
  let st:=learnedCallbackState (σ:=σ) (m:=m) (i:=j) (w:=w) (levelSeed seed j keyLen) count u v
  countedCallbackFields (h:=countHashBits σ m j count) counterRecordSeed tail st

noncomputable def promotionSeedPairs {σ m : ℕ} (seed : Seeds σ m) (B : List Level) :
    ℕ→List (ZMod (hashPrime (hashB σ m))×ZMod (hashPrime (hashB σ m)))
  | 0=>[]
  | j+1=> promotionSeedPairs seed B j++List.ofFn (levelSeed seed j (hashInputWidth σ m B j))

noncomputable def promotionPackedState {σ m : ℕ} (seed : Seeds σ m) (B : List Level)
    (j g : ℕ) (initial : ℕ→ℕ) : Packed :=
  let p:=hashPrime (hashB σ m)
  (promotionSeedPairs seed B j).foldl (fun s z=> s.push g (p*p) (digit z)) ⟨512,0,0,initial⟩

structure PausedPromotionSource {w : ℕ} (c : Config w) (g base : ℕ) (s : Packed) : Prop where
  addr : (c.mem 202).toNat=s.addr
  free : (c.mem 203).toNat=g-s.used
  active : (c.mem 205).toNat=s.value
  memory : ∀ a,512≤ a → a< base → (c.mem a).toNat=s.mem a

end ExactPatternStream.ImplementationProof
end

/- Stage.PromotionHeapImage -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks PackedRAM CounterProof HashProof

def promotionHeapBase (w σ m : ℕ) : ℕ :=
  recordsBaseAfterSeeds 512 (68*bigL σ m) (w/(2*hashQ (hashB σ m)))

noncomputable def promotionInitialRow {σ w : ℕ} (P T : List (Fin σ))
    (seed : Seeds σ P.length) (j : ℕ) : List Bool :=
  let L := lvl (seededBuild P T seed) j
  let tail := (Nat.clog 2 (L.c+2)+1)*slotBits (kCnt σ P.length) T.length+3
  trainedScanPayload seed w j L.c tail L.u L.v

def PromotionHeapImage {σ w : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (j : ℕ) (z : Config w) (payload : ℕ → List Bool) : Prop :=
  let m := P.length
  let n := T.length
  let B := seededBuild P T seed
  let counts := trainedCounts B
  let cap := countHashBits σ m j (counts j)
  let base := promotionHeapBase w σ m
  ∃ row : List Bool,
    (∀ a< j+1, ((Function.update payload j row) a).length = countPayloadBits σ m n a (counts a)) ∧
    HeaderImage z base 0 (countRecordHeap (j+1) counts (Function.update payload j row)) ∧
    (∀ a, trainedHeapBits σ m n B (j+1)≤ a → readBit z.mem base a = false) ∧
    (∀ i : ℕ, i < row.length → (i < cap ∨ 2 * cap ≤ i) →
      row[i]?.getD false = (promotionInitialRow (w:=w) P T seed j)[i]?.getD false)

namespace PromotionHeapImage
variable {σ w : ℕ} {P T : List (Fin σ)} {seed : Seeds σ P.length} {j : ℕ}
    {z d : Config w} {payload : ℕ → List Bool}

end PromotionHeapImage
end ExactPatternStream.ImplementationProof
end

/- Stage.ProjectionJobBank -/
section
namespace ExactPatternStream.HashProof

def orderedJobs : Nat → List (Nat × Nat) → Prop
  | _,[] => True
  | d,(i,_)::rest => i ≤ d ∧ orderedJobs i rest

def jobsAt (j : Nat) : List (Nat × Nat) → List Nat
  | [] => []
  | (i,x)::rest => if j=i then x::jobsAt j rest else jobsAt j rest

def boundedJobs (xs : List (Nat × Nat)) : Prop :=
  ∀ j, (jobsAt j xs).length ≤ 2

def findJobDepth (counts : Nat → Nat) : Nat → Option Nat
  | 0 => if counts 0=0 then none else some 0
  | d+1 => if counts (d+1)=0 then findJobDepth counts d else some (d+1)

end ExactPatternStream.HashProof
end

/- Stage.PackedProjectionDigits -/
section
namespace ExactPatternStream.HashProof

def frameDigits (q tag first second alpha beta : Nat) : Nat :=
  tag + 4*(first + 2^q*(second + 2^q*(alpha + 2^q*beta)))

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobBankEncoding -/
section
namespace ExactPatternStream.HashProof

def packedJobRecord (q i : Nat) (xs : List (Nat × Nat)) : Nat :=
  let ys:=jobsAt i xs
  frameDigits q ys.length (ys.getD 0 0) (ys.getD 1 0) 0 0

def packedJobBankImage (d q : Nat) (xs : List (Nat × Nat)) : List Bool :=
  (List.range (d+1)).flatMap fun i =>
    List.ofFn fun j : Fin (4*q+2) => (packedJobRecord q i xs).testBit j.val

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobDriver -/
section
namespace ExactPatternStream.HashProof

abbrev ProjectionLane (S : Type) := S → Nat → Nat → S × Option (Nat × Nat)

structure ProjectionJobs (S : Type) where
  state : S
  pending : List (Nat × Nat)

structure ProjectionJobSlots (S : Type) where
  state : S
  slots : Nat → List Nat

def jobSlotsOf {S : Type} (s : ProjectionJobs S) : ProjectionJobSlots S :=
  ⟨s.state,fun i=> jobsAt i s.pending⟩

def lemma92ProjectionJobDriver_setSlots (slots : Nat → List Nat) (i : Nat) (xs : List Nat) : Nat → List Nat :=
  fun j=> if j=i then xs else slots j

def projectionJobStep {S : Type} (d : Nat) (lane : ProjectionLane S)
    (s : ProjectionJobs S) : ProjectionJobs S :=
  match s.pending with
  | [] => s
  | (i,x)::more =>
    let (state,emit):=lane s.state i x
    match emit with
    | none => ⟨state,more⟩
    | some (y,z) =>
      ⟨state,if i< d then (i+1,y)::(i+1,z)::more else more⟩

def projectionSlotStep {S : Type} (d : Nat) (lane : ProjectionLane S)
    (s : ProjectionJobSlots S) : ProjectionJobSlots S :=
  match findJobDepth (fun i=>(s.slots i).length) d with
  | none => s
  | some i =>
    match s.slots i with
    | [] => s
    | x::rest =>
      let popped:=lemma92ProjectionJobDriver_setSlots s.slots i rest
      let (state,emit):=lane s.state i x
      match emit with
      | none => ⟨state,popped⟩
      | some (y,z) => ⟨state,if i< d then lemma92ProjectionJobDriver_setSlots popped (i+1) [y,z] else popped⟩

def JobInvariant {S : Type} (d p : Nat) (s : ProjectionJobs S) : Prop :=
  orderedJobs d s.pending ∧ boundedJobs s.pending ∧ ∀ z∈s.pending,z.2< p

def LaneValues {S : Type} (p : Nat) (lane : ProjectionLane S) : Prop :=
  ∀ s i x y z, x< p → (lane s i x).2=some (y,z) → y< p ∧ z< p

def jobTicket (d i : Nat) : Nat := 2^(d+1-i)-1

def projectionJobRank (d : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (i,_)::more => jobTicket d i + projectionJobRank d more

def projectionJobRun {S : Type} (d : Nat) (lane : ProjectionLane S) :
    Nat → ProjectionJobs S → ProjectionJobs S
  | 0,s => s
  | t+1,s => projectionJobRun d lane t (projectionJobStep d lane s)

def projectionSlotRun {S : Type} (d : Nat) (lane : ProjectionLane S) :
    Nat → ProjectionJobSlots S → ProjectionJobSlots S
  | 0,s => s
  | t+1,s => projectionSlotRun d lane t (projectionSlotStep d lane s)

end ExactPatternStream.HashProof
end

/- Stage.LinearEvaluation -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

def localInstruction {w : ℕ} (ω : ℕ → BitVec w) (c : Config w) (I : Instr) : Config w :=
  atBase c.pc (step [I] ω {c with pc:=0})

def isStraight : Instr → Bool
  | .halt | .jmp _ | .bltz _ _ | .read _ => false
  | _ => true

end ExactPatternStream.MachineProof
end

/- Stage.HashReaderPacked -/
section
namespace ExactPatternStream.HashProof
open DynBrooks PackedRAM MachineProof

def lowBits (w q : ℕ) : BitVec w := BitVec.allOnes w >>> (w-q)

def windowBits {w : ℕ} (lo hi : BitVec w) (o q : ℕ) : BitVec w :=
  ((lo >>> o) ||| (hi <<< (w-o))) &&& lowBits w q

def getFieldCode : Program :=
  [.udiv 5 1 2,.add 5 3 5,.umod 6 1 2,.load 7 5,.one 8,.add 9 5 8,.load 9 9,
   .shr 7 7 6,.sub 10 2 6,.shl 9 9 10,.bor 7 7 9,
   .sub 9 8 8,.sub 9 9 8,.sub 10 2 4,.shr 9 9 10,.band 7 7 9]

end ExactPatternStream.HashProof
end

/- Stage.HashReaderPackedWrite -/
section
namespace ExactPatternStream.HashProof
open DynBrooks PackedRAM MachineProof

def maskedWord {w : ℕ} (old mask src : BitVec w) :=
  ((old ||| mask) ^^^ mask) ||| (src &&& mask)

def writeWindow {w : ℕ} (lo hi src : BitVec w) (o q : ℕ) : BitVec w × BitVec w :=
  (maskedWord lo (lowBits w q <<< o) (src <<< o),
   maskedWord hi (lowBits w q >>> (w-o)) (src >>> (w-o)))

def writeField {w : ℕ} (mem : ℕ→BitVec w) (base i q : ℕ) (src : BitVec w) : ℕ→BitVec w :=
  let a:=base+i/w
  let pair:=writeWindow (mem a) (mem (a+1)) src (i%w) q
  Function.update (Function.update mem a pair.1) (a+1) pair.2

def putFieldCode : Program :=
  [.udiv 5 1 2,.add 5 3 5,.umod 6 1 2,.load 7 5,.one 8,.add 9 5 8,.load 10 9,
   .sub 11 2 4,.sub 12 8 8,.sub 12 12 8,.shr 12 12 11,.sub 11 2 6,.shl 13 12 6,
   .bor 7 7 13,.bxor 7 7 13,.shl 14 15 6,.band 14 14 13,.bor 7 7 14,.store 5 7,
   .shr 13 12 11,.bor 10 10 13,.bxor 10 10 13,.shr 14 15 11,.band 14 14 13,.bor 10 10 14,.store 9 10]

end ExactPatternStream.HashProof
end

/- Stage.PackedFieldStoreFrame -/
section
namespace ExactPatternStream.HashProof
open DynBrooks PackedRAM MachineProof

def putFieldCells (base i w : ℕ) : Finset ℕ :=
  Finset.range 16 ∪ {base+i/w,base+i/w+1}

end ExactPatternStream.HashProof
end

/- Stage.TriggerCircuit -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof

def bitWord (w : ℕ) (b : Bool) : BitVec w := if b then 1 else 0

def eqWord {w : ℕ} (x y : BitVec w) : BitVec w :=
  1-((x ^^^ y)/(x ^^^ y))

def eqOps (z x y : ℕ) : List Assignment :=
  [⟨.xor,z,x,y⟩,⟨.div,z,z,z⟩,⟨.sub,z,8,z⟩]

def triggerOps : List Assignment :=
  eqOps 9 0 1 ++ eqOps 10 0 2 ++ eqOps 11 4 3 ++
  [⟨.add,13,3,8⟩] ++ eqOps 12 4 13 ++
  [⟨.mul,14,11,5⟩,⟨.mul,15,12,6⟩,⟨.add,14,14,15⟩,⟨.mul,14,10,14⟩,
   ⟨.add,15,4,8⟩,⟨.sub,15,15,12⟩,⟨.mul,4,9,15⟩,
   ⟨.sub,15,8,9⟩,⟨.mul,15,15,7⟩,⟨.mul,5,9,5⟩,⟨.add,5,5,15⟩]

end ExactPatternStream.MachineProof
end

/- Stage.OnlineReportHash -/
section
namespace ExactPatternStream.OnlineReport

inductive LeafItem where
  | one (x : Leaf)
  | padding (n : ℕ)
  deriving DecidableEq

def LeafItem.expand : LeafItem → List Leaf
  | .one x => [x]
  | .padding n => List.replicate n .hash

def appendItem {p : ℕ} (a : ZMod p) (q : ℕ × ZMod p) : LeafItem → ℕ × ZMod p
  | .one x => (q.1+1,q.2*a+fpEnc p x)
  | .padding n => (q.1+n,q.2*a^n)

def patternStep {p : ℕ} (a : ZMod p) (q : ℕ × ZMod p) :
    Option LeafItem → ℕ × ZMod p
  | none => (0,0)
  | some item => appendItem a q item

def suffixStep (X : List Leaf) : Option LeafItem → List Leaf
  | none => []
  | some item => X++item.expand

def readItem {p : ℕ} (a : ZMod p) (limit : ℕ) (q : ℕ × ZMod p) :
    LeafItem → ℕ × ZMod p
  | .one x => if q.1 < limit then (q.1+1,q.2*a+fpEnc p x) else q
  | .padding n => let d:=min n (limit-q.1); (q.1+d,q.2*a^d)

end ExactPatternStream.OnlineReport
end

/- Stage.CompletenessEnds -/
section
namespace ExactPatternStream.CompletenessProof
open ExactPatternStream ResidualProof

def lemma92CompletenessEnds_Stops (B : List Level) : Prop :=
  (lvl B (topIndex B)).c=(lvl B (topIndex B)).mi

def Tracks (m a : ℕ) (L : Level) (x : ℕ) : Prop :=
  x∈occSet L ∧ L.e x≤ L.Tbar.length ∧
    slice L.Tbar ((x+L.mi)*L.w) (L.e x)=L.Res ∧ L.γ (L.e x)=a+m

end ExactPatternStream.CompletenessProof
end

/- Stage.FullGroups -/
section
namespace ExactPatternStream.CompletenessProof
open ExactPatternStream

def chunks {A B : Type*} (f : List A → B) (S : List A) (g : ℕ) : List B :=
  (List.range (S.length/g)).map fun j => f (slice S (j*g) ((j+1)*g))

end ExactPatternStream.CompletenessProof
end

/- Stage.PadGeometry -/
section
namespace ExactPatternStream.CompletenessProof
open ExactPatternStream

structure lemma92PadGeometry_Valid {α : Type*} (S : List α) (u v : α) (c p : ℕ) (xs : List ℕ) : Prop where
  sep : xs.Pairwise (fun a b => a+c+1 ≤ b)
  at_pos : ∀ a ∈ xs, p ≤ a ∧ a+c+1 ≤ S.length ∧ slice S a (a+c+1) = List.replicate c u ++ [v]

def lemma92PadGeometry_piece {α : Type*} (S : List α) (u v hash : α) (c p a : ℕ) : List α :=
  let X := slice S p a
  X ++ List.replicate c u ++ [v] ++ List.replicate (padCount c X.length) hash

def lemma92PadGeometry_marks (n : ℕ) : List Bool := List.replicate (n-1) false ++ [true]

end ExactPatternStream.CompletenessProof
end

/- Stage.LevelShape -/
section
namespace ExactPatternStream.CompletenessProof
open ExactPatternStream

def nodeAnn : ParseTree → Bool
  | .base _ a => a
  | .padding _ _ => false
  | .node _ a _ => a

structure Shape (w : ℕ) (S : List ParseTree) (A : List Bool) (stack : List ParseTree) : Prop where
  annotationSize : A.length=S.length+1
  annotated : ∀ j (hj : j< S.length), A.getD j false=nodeAnn S[j]
  noMarkers : ∀ i, Label.marker i∉labels S
  width : ∀ t∈S, t.leaves.length=w
  remainder : (leavesOf stack).length< w

def paddedNodes (S : List ParseTree) (A : List Bool) (i w : ℕ) (u : Label) (c : ℕ) (v : Label) :=
  expand S (padRho (labels S) A u c v) (.padding i w)
def paddedBits (S : List ParseTree) (A : List Bool) (i : ℕ) (u : Label) (c : ℕ) (v : Label) :=
  (pad (labels S) A u c v (.marker i)).2
def payload (S : List ParseTree) (A : List Bool) (i w : ℕ) (u : Label) (c : ℕ) (v : Label) :=
  (paddedBits S A i u c v).zip (paddedNodes S A i w u c v)
def groupedBits (C : List Bool) (q g : ℕ) := (List.range (q+1)).map (fun j => C.getD (j*g) false)
def tailNodes (Z : List (Bool×ParseTree)) (g : ℕ) :=
  (slice Z ((Z.length/g)*g) Z.length).map Prod.snd

end ExactPatternStream.CompletenessProof
end

/- Stage.ReachableShape -/
section
namespace ExactPatternStream.CompletenessProof
open ExactPatternStream ResidualProof

def BothShapes (L : Level) := Shape L.w L.P L.AP L.stackP ∧ Shape L.w L.T L.AT L.stackT

end ExactPatternStream.CompletenessProof
end

/- Stage.OnlineReportRun -/
section
namespace ExactPatternStream.OnlineReport
open ImplementationProof CompletenessProof

def terminalSymbol (L : Level) := (labels L.P).getD 1 default

def lemma92OnlineReportRun_PrefixRun (L : Level) :=
  slice (labels L.P) 1 (L.c+1)=List.replicate L.c (terminalSymbol L)

def startScan (u : Label) (c : ℕ) (q : TriggerState c) : Bool :=
  decide (c≤ q.1.val) && (if c< q.1.val then alphaOf u else q.2)

end ExactPatternStream.OnlineReport
end

/- Stage.OnlineReport -/
section
namespace ExactPatternStream.OnlineReport
open CompletenessProof ImplementationProof

def cell (L : Level) (j : ℕ) : List Leaf := ((L.Tbar.drop (j*L.w)).take L.w)

def rawCount (S : List Leaf) := (erase S .hash).length

def acceptsCell {p : ℕ} (a : ZMod p) (L : Level) (j : ℕ) (items : List LeafItem) : Bool :=
  startScan (terminalSymbol L) L.c (((labels L.T).take j).foldl
    (triggerRead (terminalSymbol L) L.c) (triggerStart L.c (L.AT.getD 0 false))) &&
    decide (items.foldl (readItem a L.Res.length) (0,0) = fR a L.Res)

end ExactPatternStream.OnlineReport
end

/- Stage.OnlineReportTime -/
section
namespace ExactPatternStream.OnlineReport
open CompletenessProof

structure ScanState (p : ℕ) where
  digest : ℕ × ZMod p
  raw : ℕ
  accepted : Option ℕ

def itemRaw : LeafItem → ℕ
  | .one .hash => 0
  | .one _ => 1
  | .padding _ => 0

def scanInit {p : ℕ} (pattern : ℕ × ZMod p) (base : ℕ) : ScanState p :=
  ⟨(0,0),base,if (0,0)=pattern then some base else none⟩

def scanStep {p : ℕ} (a : ZMod p) (pattern : ℕ × ZMod p) (q : ScanState p)
    (item : LeafItem) : ScanState p :=
  let digest := readItem a pattern.1 q.digest item
  let raw := q.raw + itemRaw item
  ⟨digest,raw,if q.digest.1< pattern.1 ∧ digest=pattern then some raw else q.accepted⟩

def lemma92OnlineReportTime_observed {p : ℕ} (a : ZMod p) (R : List Leaf) (base : ℕ) (X : List Leaf) :
    ScanState p :=
  ⟨fR a (X.take R.length), base+rawCount X,
    if fR a (X.take R.length)=fR a R then some (base+rawCount (X.take R.length)) else none⟩

def reportTime {p : ℕ} (a : ZMod p) (L : Level) (j : ℕ) (items : List LeafItem) : Option ℕ :=
  if startScan (terminalSymbol L) L.c (((labels L.T).take j).foldl
      (ImplementationProof.triggerRead (terminalSymbol L) L.c)
      (ImplementationProof.triggerStart L.c (L.AT.getD 0 false))) then
    (items.foldl (scanStep a (fR a L.Res))
      (scanInit (fR a L.Res) (rawCount (L.Tbar.take (j*L.w))))).accepted
  else none

end ExactPatternStream.OnlineReport
end

/- Stage.OnlineReportTrace -/
section
namespace ExactPatternStream.OnlineReport
open CompletenessProof

mutual
  def nodeItems : ParseTree → List LeafItem
    | .base x _ => [.one x]
    | .padding _ w => [.padding w]
    | .node _ _ cs => childItems cs
  def childItems : List (Bool × ParseTree) → List LeafItem
    | [] => []
    | (_,t)::ts => nodeItems t ++ childItems ts
end

def patternEvents (L : Level) : List (Option LeafItem) :=
  L.P.flatMap (fun t => (nodeItems t).map some ++ [none]) ++ (L.stackP.flatMap nodeItems).map some

def textItems (L : Level) (j : ℕ) : List LeafItem :=
  if hj : j< L.T.length then nodeItems L.T[j] else L.stackT.flatMap nodeItems

end ExactPatternStream.OnlineReport
end

/- Stage.AnnotationPad -/
section
namespace ExactPatternStream.AnnotationProof

def Follows (S : List Label) (A : List Bool) : Prop :=
  ∀ x, 1 ≤ x → x ≤ S.length → A.getD x false = alphaOf (S.getD (x-1) default)

def lemma92AnnotationPad_marks (n : ℕ) : List Bool := List.replicate (n-1) false ++ [true]

end ExactPatternStream.AnnotationProof
end

/- Stage.RawHeads -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof

def RawHead (leaves : List Leaf) := ∃ a, leaves.head?=some (.sym a)
def RawNodes (skip : ℕ) (S : List ParseTree) := ∀ j (hj : j< S.length), skip≤ j → RawHead S[j].leaves

end ExactPatternStream.SoundProof
end

/- Stage.ReachableHeads -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof ResidualProof

structure HeadInvariant (L : Level) : Prop where
  pat : RawNodes 1 L.P
  txt : RawNodes 0 L.T
  residual : L.Res ≠ [] → RawHead L.Res

end ExactPatternStream.SoundProof
end

/- Stage.Adjacent -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof ResidualProof

structure Core (D : Level) (w : ℕ) (P T : List ParseTree) (A C : List Bool) (sP sT : List ParseTree) : Prop where
  pat : D.P=P
  txt : D.T=T
  pbits : D.AP=A
  tbits : D.AT=C
  pstack : D.stackP=sP
  tstack : D.stackT=sT
  width : D.w=w

structure Adjacent (F : GroupHash) (L D : Level) : Prop where
  distinct : L.u≠L.v
  span : L.g≤ L.P.length
  word : slice (labels L.P) 1 L.g=List.replicate L.c L.u++[L.v]
  first : padRho (labels L.P) L.AP L.u L.c L.v L.g=L.g
  rho : L.rhoT=padRho (labels L.T) L.AT L.u L.c L.v
  ppadding : L.hatP=(pad (labels L.P) L.AP L.u L.c L.v (.marker L.i)).1
  tpadding : L.hatT=(pad (labels L.T) L.AT L.u L.c L.v (.marker L.i)).1
  pnodes : L.hatPt=paddedNodes L.P L.AP L.i L.w L.u L.c L.v
  tnodes : L.hatTt=paddedNodes L.T L.AT L.i L.w L.u L.c L.v
  next : let p:=padGroup F L.i L.w L.u L.c L.v L.P L.AP
         let t:=padGroup F L.i L.w L.u L.c L.v L.T L.AT
         Core D (L.w*L.g) p.2.2.2.2.1 t.2.2.2.2.1 p.2.2.2.2.2.1 t.2.2.2.2.2.1
           (p.2.2.2.2.2.2++L.stackP) (t.2.2.2.2.2.2++L.stackT)

end ExactPatternStream.SoundProof
end

/- Stage.OnlineReportSeeded -/
section
namespace ExactPatternStream.OnlineReport

def outputFlag {p : ℕ} (a : ZMod p) (L : Level) (t : ℕ) : Bool :=
  (List.range (L.T.length+1)).any (fun j => decide (reportTime a L j (textItems L j)=some t))

end ExactPatternStream.OnlineReport
end

/- Stage.OnlineReportPulse -/
section
namespace ExactPatternStream.OnlineReport

def readScan {p : ℕ} (a : ZMod p) (R : List Leaf) (base : ℕ) (items : List LeafItem) : ScanState p :=
  items.foldl (scanStep a (fR a R)) (scanInit (fR a R) base)

def pulseAt {p : ℕ} (a : ZMod p) (R : List Leaf) (base t : ℕ) (items : List LeafItem) : Prop :=
  (scanInit (fR a R) base).accepted=some t ∨
    ∃ pre item post, items=pre++item::post ∧
      (readScan a R base pre).accepted≠some t ∧
      (scanStep a (fR a R) (readScan a R base pre) item).accepted=some t

end ExactPatternStream.OnlineReport
end

/- Stage.OnlineReportEmit -/
section
namespace ExactPatternStream.OnlineReport

def newPulse {p : ℕ} (q q' : ScanState p) : List ℕ :=
  if q'.accepted=q.accepted then [] else q'.accepted.toList

def emissions {p : ℕ} (a : ZMod p) (pattern : ℕ × ZMod p) (q : ScanState p) :
    List LeafItem → List ℕ
  | [] => []
  | i::rest =>
    let q':=scanStep a pattern q i
    newPulse q q' ++ emissions a pattern q' rest

def cellEmissions {p : ℕ} (a : ZMod p) (pattern : ℕ × ZMod p) (base : ℕ) (items : List LeafItem) : List ℕ :=
  let q:=scanInit pattern base
  q.accepted.toList ++ emissions a pattern q items

def consume {p : ℕ} (a : ZMod p) (pattern : ℕ × ZMod p) (q : ScanState p) :
    List LeafItem → List ℕ × ℕ
  | [] => ([],q.raw)
  | i::items =>
      let next:=scanStep a pattern q i
      let rest:=consume a pattern next items
      (newPulse q next ++ rest.1,rest.2)

end ExactPatternStream.OnlineReport
end

/- Stage.OnlineReportStream -/
section
namespace ExactPatternStream.OnlineReport
open ImplementationProof CompletenessProof

abbrev Frame := List LeafItem × Label

def frameRead {p : ℕ} (a : ZMod p) (pattern : ℕ × ZMod p) (u : Label) (c : ℕ)
    (q : TriggerState c) (clock : ℕ) (items : List LeafItem) : List ℕ :=
  if startScan u c q then cellEmissions a pattern clock items else []

def framesRaw (ns : List Frame) :=
  rawCount ((ns.flatMap Prod.fst).flatMap LeafItem.expand)

def frameAt (ns : List Frame) (tail : List LeafItem) (j : ℕ) :=
  (ns[j]?.map Prod.fst).getD tail

def streamFrames {p : ℕ} (a : ZMod p) (pattern : ℕ × ZMod p) (u : Label) (c : ℕ)
    (tail : List LeafItem) : TriggerState c → ℕ → List Frame → List ℕ
  | q, clock, [] => frameRead a pattern u c q clock tail
  | q, clock, n::ns =>
      let init := scanInit pattern clock
      let result := consume a pattern init n.1
      let out := if startScan u c q then init.accepted.toList ++ result.1 else []
      out ++ streamFrames a pattern u c tail (triggerRead u c q n.2) result.2 ns

def actualFrames (L : Level) : List Frame := L.T.map fun t => (nodeItems t,t.label)

end ExactPatternStream.OnlineReport
end

/- Stage.OnlineGroup -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream.CompletenessProof

variable {α β δ L : Type*}

inductive LevelEvent (L α : Type*) where
  | leaf (item : L)
  | done (label : α)

namespace LevelEvent
def leaf? : LevelEvent L α → Option L
  | .leaf x => some x | .done _ => none

def done? : LevelEvent L α → Option α
  | .leaf _ => none | .done a => some a

end LevelEvent

def groupFeed (c : ℕ) (init : δ) (step : δ → α → δ) (finish : δ → β) :
    ℕ → δ → List (LevelEvent L α) → List (LevelEvent L β) × (ℕ × δ)
  | r, d, [] => ([],r,d)
  | r, d, .leaf x :: es =>
      let tail := groupFeed c init step finish r d es
      (.leaf x :: tail.1, tail.2)
  | 0, d, .done a :: es =>
      let tail := groupFeed c init step finish (c+1) init es
      (.done (finish (step d a)) :: tail.1, tail.2)
  | r+1, d, .done a :: es => groupFeed c init step finish r (step d a) es

def groupLabels (c : ℕ) (init : δ) (step : δ → α → δ) (finish : δ → β) :
    ℕ → δ → List α → List β × (ℕ × δ)
  | r, d, [] => ([],r,d)
  | 0, d, a::as =>
      let tail := groupLabels c init step finish (c+1) init as
      (finish (step d a) :: tail.1, tail.2)
  | r+1, d, a::as => groupLabels c init step finish r (step d a) as

end ExactPatternStream.ImplementationProof
end

/- Stage.OnlineTrace -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream.CompletenessProof

variable {α β δ L : Type*}

abbrev TraceNode (L α : Type*) := List L × α

def nodeEvents (n : TraceNode L α) : List (LevelEvent L α) :=
  n.1.map LevelEvent.leaf ++ [.done n.2]

def levelTrace (nodes : List (TraceNode L α)) (trailing : List L) : List (LevelEvent L α) :=
  nodes.flatMap nodeEvents ++ trailing.map LevelEvent.leaf

def groupedNode (init : δ) (step : δ → α → δ) (finish : δ → β) (xs : List (TraceNode L α)) :
    TraceNode L β := (xs.flatMap Prod.fst, finish ((xs.map Prod.snd).foldl step init))

end ExactPatternStream.ImplementationProof
end

/- Stage.OnlineReportEvents -/
section
namespace ExactPatternStream.OnlineReport
open ImplementationProof

def reportEvents {p : ℕ} (a : ZMod p) (pattern : ℕ × ZMod p) (u : Label) (c : ℕ) :
    TriggerState c → ScanState p → List (LevelEvent LeafItem Label) → List ℕ
  | _, _, [] => []
  | run,q,.leaf i::es =>
      let next:=scanStep a pattern q i
      (if startScan u c run then newPulse q next else []) ++
        reportEvents a pattern u c run next es
  | run,q,.done label::es =>
      let next:=triggerRead u c run label
      let fresh:=scanInit pattern q.raw
      (if startScan u c next then fresh.accepted.toList else []) ++
        reportEvents a pattern u c next fresh es

def beginEvents {p : ℕ} (a : ZMod p) (pattern : ℕ × ZMod p) (u : Label) (c : ℕ)
    (run : TriggerState c) (clock : ℕ) (es : List (LevelEvent LeafItem Label)) :=
  let q:=scanInit pattern clock
  (if startScan u c run then q.accepted.toList else []) ++ reportEvents a pattern u c run q es

end ExactPatternStream.OnlineReport
end

/- Stage.OnlineReportLatch -/
section
namespace ExactPatternStream.OnlineReport
open ImplementationProof

structure ReportLatch (p c : ℕ) where
  run : TriggerState c
  scan : ScanState p
  hit : Bool

def latchStep {p c : ℕ} (a : ZMod p) (pat : ℕ × ZMod p) (u : Label)
    (z : ReportLatch p c) : LevelEvent LeafItem Label → ReportLatch p c
  | .leaf i =>
    let q:=scanStep a pat z.scan i
    ⟨z.run,q, (z.hit && decide (itemRaw i=0)) ||
      (startScan u c z.run && decide (q.accepted≠z.scan.accepted))⟩
  | .done v =>
    let r:=triggerRead u c z.run v
    let q:=scanInit pat z.scan.raw
    ⟨r,q,z.hit || (startScan u c r && q.accepted.isSome)⟩

def latchInit {p c : ℕ} (pat : ℕ × ZMod p) (u : Label) (r : TriggerState c) (b : ℕ) : ReportLatch p c :=
  let q:=scanInit pat b
  ⟨r,q,startScan u c r && q.accepted.isSome⟩

end ExactPatternStream.OnlineReport
end

/- Stage.BareLatch -/
section
namespace ExactPatternStream.OnlineReport
open ImplementationProof

structure BareLatch (p c : ℕ) where
  run : TriggerState c
  digest : ℕ × ZMod p
  hit : Bool

def bare {p c : ℕ} (r : ReportLatch p c) : BareLatch p c := ⟨r.run,r.scan.digest,r.hit⟩

def bareStep {p c : ℕ} (a : ZMod p) (pat : ℕ × ZMod p) (u : Label)
    (r : BareLatch p c) : LevelEvent LeafItem Label → BareLatch p c
  | .leaf x =>
    let q:=readItem a pat.1 r.digest x
    let crosses:=decide (r.digest.1< pat.1 ∧ q=pat)
    ⟨r.run,q,(r.hit && decide (itemRaw x=0)) || (startScan u c r.run && crosses)⟩
  | .done x =>
    let s:=triggerRead u c r.run x
    ⟨s,(0,0),r.hit || (startScan u c s && decide ((0,0)=pat))⟩

def bareInit {p c : ℕ} (pat : ℕ × ZMod p) (u : Label) (r : TriggerState c) : BareLatch p c :=
  ⟨r,(0,0),startScan u c r && decide ((0,0)=pat)⟩

def lemma92BareLatch_Valid {p : ℕ} (pat : ℕ × ZMod p) (q : ScanState p) :=
  q.digest.1< pat.1 → q.accepted=none

end ExactPatternStream.OnlineReport
end

/- Stage.ReportCompletionRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof OnlineReport

def doneReportOps : List Assignment :=
  [⟨.add,21,3,8⟩] ++ eqOps 22 4 3 ++ eqOps 23 4 21 ++
  [⟨.mul,22,22,5⟩,⟨.mul,23,23,6⟩,⟨.or,22,22,23⟩,
   ⟨.xor,17,17,17⟩,⟨.xor,18,18,18⟩] ++ eqOps 23 19 17 ++ eqOps 24 20 18 ++
  [⟨.mul,22,22,23⟩,⟨.mul,22,22,24⟩,⟨.or,16,16,22⟩]

end ExactPatternStream.MachineProof
end

/- Stage.ProjectionJobChildren -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

def jobChildrenArgs : List Assignment :=
  [⟨.one,10,0,0⟩,⟨.add,11,10,10⟩,⟨.shr,12,27,11⟩,
   ⟨.shl,15,29,12⟩,⟨.add,15,28,15⟩,⟨.shl,15,15,11⟩,⟨.add,15,11,15⟩,
   ⟨.add,1,34,10⟩,⟨.mul,1,1,27⟩,⟨.add,1,30,1⟩,
   ⟨.or,2,25,25⟩,⟨.or,3,26,26⟩,⟨.or,4,27,27⟩]

def jobChildrenCode : Program := jobChildrenArgs.map Assignment.instr ++ putFieldCode

end ExactPatternStream.HashProof
end

/- Stage.PackedFieldReadFrame -/
section
namespace ExactPatternStream.HashProof
open DynBrooks PackedRAM MachineProof

def getFieldCells : Finset ℕ := {5,6,7,8,9,10}

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobTagRead -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof

def jobTagArgs : List Assignment :=
  [⟨.or,1,30,30⟩,⟨.or,2,21,21⟩,⟨.or,3,22,22⟩,⟨.one,4,0,0⟩,⟨.add,4,4,4⟩]

end ExactPatternStream.HashProof
end

/- Stage.CounterSlotDispatchRAM -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM

def slotDispatchOps : List Assignment :=
  [⟨.one,8,0,0⟩,⟨.or,20,7,7⟩,⟨.or,5,28,28⟩,⟨.sub,14,7,8⟩]

def slotDispatchCode (vacant : ℕ) : Program :=
  slotDispatchOps.map Assignment.instr ++ [.bltz 14 vacant]

end ExactPatternStream.CounterProof
end

/- Stage.CounterSlotRootRAM -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM

def rootSlotCode (root : ℕ) : Program :=
  [.one 8,.sub 14 29 8,.bltz 14 root]

end ExactPatternStream.CounterProof
end

/- Stage.CounterSlotAdvanceRAM -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM

def slotAdvanceOps : List Assignment :=
  [⟨.add,24,24,27⟩,⟨.one,8,0,0⟩,⟨.sub,29,29,8⟩,⟨.or,1,24,24⟩,
   ⟨.or,2,25,25⟩,⟨.or,3,26,26⟩,⟨.or,4,27,27⟩]

def slotAdvanceCode (next : ℕ) : Program :=
  slotAdvanceOps.map Assignment.instr ++ [.jmp next]

end ExactPatternStream.CounterProof
end

/- Stage.CounterSlots -/
section
namespace ExactPatternStream.CounterProof

def cellDigit {k N : ℕ} (x : Cell k N) : ℕ := 1+(x.1.val+2^(k+1)*x.2.val)

def decodeDigit (k d : ℕ) : ℕ × ℕ := ((d-1)%2^(k+1),(d-1)/2^(k+1))

def mergeDigit (k N a b : ℕ) : ℕ :=
  cellDigit (pack k N (roundK k (val (decodeDigit k a)+val (decodeDigit k b))))

abbrev SlotStack := List ℕ × ℕ

def pushSlots (k N : ℕ) : List ℕ → ℕ → ℕ → SlotStack
  | [], _, x => ([],x)
  | d::ds, root, x => if d=0 then (x::ds,root) else
    let q:=pushSlots k N ds root (mergeDigit k N d x)
    (0::q.1,q.2)

def slotsOf {k N : ℕ} : (t : ℕ) → Pipe (Cell k N) t → SlotStack
  | 0,s => ([],cellDigit s)
  | t+1,(d,s) =>
    let q:=slotsOf t s
    ((d.map cellDigit).getD 0::q.1,q.2)

def slotsRead (k N : ℕ) (q : SlotStack) (x : ℕ×ℕ) :=
  pushSlots k N q.1 q.2 (cellDigit (pack k N x))

end ExactPatternStream.CounterProof
end

/- Stage.PackedCounterCodec -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof

def decodeCounterPairOps : List Assignment :=
  [⟨.sub,22,20,8⟩,⟨.mod,1,22,23⟩,⟨.div,2,22,23⟩,
   ⟨.sub,22,21,8⟩,⟨.mod,3,22,23⟩,⟨.div,4,22,23⟩]

def encodeCounterResultOps : List Assignment :=
  [⟨.mul,22,23,9⟩,⟨.add,15,22,8⟩,⟨.add,15,15,6⟩]

end ExactPatternStream.CounterProof
end

/- Stage.CounterMergeRAM -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof

def mergeCounterCode : Program :=
  [.one 6,.add 7 5 6,.shl 8 1 2,.shl 9 3 4,.add 8 8 9,.sub 9 6 6,
   .shr 10 8 7,.sub 10 10 6,.bltz 10 12,.shr 8 8 6,.add 9 9 6,.jmp 6]

structure lemma92CounterMergeRAM_MergeLoop {w : ℕ} (c : Config w) (k x a : ℕ) : Prop where
  pc : c.pc=6
  unit : c.mem 6=1
  threshold : (c.mem 7).toNat=k+1
  mantissa : (c.mem 8).toNat=x/2^a
  exponent : (c.mem 9).toNat=a

end ExactPatternStream.ImplementationProof
end

/- Stage.PackedCounterCarry -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof ImplementationProof PackedRAM

def counterCarryCode (entry : ℕ) : Program :=
  (decodeCounterPairOps.map Assignment.instr ++
    mergeCounterCode.map (offsetInstr (entry+6))) ++
  encodeCounterResultOps.map Assignment.instr

def CounterCarryAt (Q : Program) (entry : ℕ) : Prop :=
  ∀ j<21,Q[entry+j]?=(counterCarryCode entry)[j]?

def counterCarryCells : Finset ℕ :=
  regCells decodeCounterPairOps ∪ {6,7,8,9,10} ∪ regCells encodeCounterResultOps

end ExactPatternStream.CounterProof
end

/- Stage.OccupiedCounterSlotRAM -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM HashProof

def clearCarryOps : List Assignment :=
  [⟨.or,21,15,15⟩,⟨.or,1,24,24⟩,⟨.or,2,25,25⟩,⟨.or,3,26,26⟩,
    ⟨.or,4,27,27⟩,⟨.xor,15,15,15⟩]

def occupiedSlotCells (base offset w : ℕ) : Finset ℕ :=
  counterCarryCells ∪ regCells clearCarryOps ∪ putFieldCells base offset w

end ExactPatternStream.CounterProof
end

/- Stage.CounterSlotReadRAM -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM HashProof

def loadSlotCells : Finset ℕ := getFieldCells∪regCells slotDispatchOps

end ExactPatternStream.CounterProof
end

/- Stage.CounterStackCode -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof HashProof

def counterStackParts (entry ret : ℕ) : List Program :=
  [rootSlotCode (entry+85),
   getFieldCode,
   slotDispatchCode (entry+85),
   counterCarryCode (entry+24),
   clearCarryOps.map Assignment.instr,
   putFieldCode,
   slotAdvanceCode entry,
   [.bor 15 21 21] ++ putFieldCode,
   [.jmp ret]]

def counterStackCode (entry ret : ℕ) : Program :=
  (counterStackParts entry ret).flatten

def CounterStackAt (Q : Program) (entry ret : ℕ) : Prop :=
  ∀ j < (counterStackCode entry ret).length,Q[entry+j]?=(counterStackCode entry ret)[j]?

structure CounterStackSites (Q : Program) (entry ret : ℕ) : Prop where
  root : ∀ j < 3,Q[entry+j]?=(rootSlotCode (entry+85))[j]?
  load : ∀ j < 16,Q[entry+3+j]?=getFieldCode[j]?
  dispatch : ∀ j < 5,Q[entry+19+j]?=(slotDispatchCode (entry+85))[j]?
  carry : CounterCarryAt Q (entry+24)
  clear : ∀ j < clearCarryOps.length,Q[entry+45+j]?=clearCarryOps[j]?.map Assignment.instr
  store : ∀ j < 26,Q[entry+51+j]?=putFieldCode[j]?
  advance : ∀ j < 8,Q[entry+77+j]?=(slotAdvanceCode entry)[j]?
  vacant : Q[entry+85]?=some (.bor 15 21 21)
  vacantStore : ∀ j < 26,Q[entry+86+j]?=putFieldCode[j]?
  leave : Q[entry+112]?=some (.jmp ret)

end ExactPatternStream.CounterProof
end

/- Stage.CounterSlotBudget -/
section
namespace ExactPatternStream.CounterProof

def slotWeight (k d : ℕ) : ℕ := val (decodeDigit k d)

def slotMass (k : ℕ) (xs : List ℕ) : ℕ := (xs.map (slotWeight k)).sum

end ExactPatternStream.CounterProof
end

/- Stage.StackRegisters -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM HashProof

structure StackRegs (w k base off width remain carry : ℕ) (c : Config w) : Prop where
  offsetAt : (c.mem 1).toNat = off
  wordAt : (c.mem 2).toNat = w
  baseAt : (c.mem 3).toNat = base
  widthAt : (c.mem 4).toNat = width
  carryAt : (c.mem 21).toNat = carry
  radix : (c.mem 23).toNat = 2^(k+1)
  cursor : (c.mem 24).toNat = off
  wordSaved : (c.mem 25).toNat = w
  baseSaved : (c.mem 26).toNat = base
  widthSaved : (c.mem 27).toNat = width
  precision : (c.mem 28).toNat = k
  remaining : (c.mem 29).toNat = remain

def stackStepCells (base off w : ℕ) : Finset ℕ :=
  Finset.range 30 ∪ {base+off/w,base+off/w+1}

end ExactPatternStream.CounterProof
end

/- Stage.StackPushPrologue -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM

def stackPushOps (incoming origin depth : ℕ) : List Assignment :=
  [⟨.or,21,incoming,incoming⟩,⟨.or,24,origin,origin⟩,⟨.or,29,depth,depth⟩,
   ⟨.or,1,24,24⟩,⟨.or,2,25,25⟩,⟨.or,3,26,26⟩,⟨.or,4,27,27⟩]

end ExactPatternStream.CounterProof
end

/- Stage.StackPaddingControl -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM

def stackPadTest (done : ℕ) : Program :=
  [.one 32,.sub 35 34 32,.bltz 35 done,.bor 34 35 35]

end ExactPatternStream.CounterProof
end

/- Stage.ProjectionJobScanCode -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof

def jobScanCode (entry hit miss : ℕ) : Program :=
  stackPadTest miss ++ jobTagArgs.map Assignment.instr ++ getFieldCode ++
    slotDispatchCode (entry+32) ++ [.bor 20 30 30,.jmp hit,.sub 30 30 23,.jmp entry]

structure JobScanAt (P : Program) (entry hit miss : ℕ) : Prop where
  count : ∀ j<4,P[entry+j]?=(stackPadTest miss)[j]?
  args : ∀ j<5,P[entry+4+j]?=jobTagArgs[j]?.map Assignment.instr
  read : ∀ j<16,P[entry+4+5+j]?=getFieldCode[j]?
  tag : ∀ j<5,P[entry+25+j]?=(slotDispatchCode (entry+32))[j]?
  save : P[entry+30]?=some (.bor 20 30 30)
  found : P[entry+31]?=some (.jmp hit)
  down : P[entry+32]?=some (.sub 30 30 23)
  back : P[entry+33]?=some (.jmp entry)

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobScanCycle -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof

def jobScanCells : Finset ℕ := Finset.range 11 ∪ {14,20,30,32,34,35}

structure JobScanFrame {w : ℕ} (a b : Config w) : Prop where
  input : b.input=a.input
  output : b.output=a.output
  coins : b.coinPos=a.coinPos
  keep : ∀ i∉jobScanCells,b.mem i=a.mem i
  used : b.written⊆a.written∪jobScanCells

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobScan -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof

def lemma92ProjectionJobScan_selectedJob (jobs : List (ℕ×ℕ)) : ℕ→Option ℕ
  | 0=> none
  | n+1=> findJobDepth (fun j=>(jobsAt j jobs).length) n

def lemma92ProjectionJobScan_ScanResult {w : ℕ} (c : Config w) (entry miss origin width : ℕ) : Option ℕ→Prop
  | none=> c.pc=miss
  | some i=> c.pc=entry ∧ (c.mem 20).toNat=origin+i*width ∧ (c.mem 34).toNat=i

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobSearchABI -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

def jobSearchEnter : List Assignment :=
  [⟨.or,18,32,32⟩,⟨.or,29,30,30⟩,⟨.mul,20,17,23⟩,⟨.add,30,29,20⟩,
   ⟨.one,34,0,0⟩,⟨.add,34,34,17⟩]

def jobSearchRestore : List Assignment := [⟨.or,30,29,29⟩,⟨.or,32,18,18⟩]

def jobSearchExit (dst : ℕ) : Program := jobSearchRestore.map Assignment.instr ++ [.jmp dst]

def jobSearchCode (entry hit miss : ℕ) : Program := jobSearchEnter.map Assignment.instr ++
  jobScanCode (entry+6) (entry+40) (entry+43) ++ jobSearchExit hit ++ jobSearchExit miss

structure JobSearchExitAt (P : Program) (entry dst : ℕ) : Prop where
  args : ∀ j<2,P[entry+j]?=jobSearchRestore[j]?.map Assignment.instr
  jump : P[entry+2]?=some (.jmp dst)

structure JobSearchAt (P : Program) (entry hit miss : ℕ) : Prop where
  enter : ∀ j<6,P[entry+j]?=jobSearchEnter[j]?.map Assignment.instr
  scan : JobScanAt P (entry+6) (entry+40) (entry+43)
  found : JobSearchExitAt P (entry+40) hit
  empty : JobSearchExitAt P (entry+43) miss

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobSearch -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

def jobSearchCells : Finset ℕ := insert 18 (insert 29 jobScanCells)

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobRecordWords -/
section
namespace ExactPatternStream.HashProof

def popJobWord {w : Nat} (word shift : BitVec w) : BitVec w × BitVec w :=
  let one : BitVec w := 1
  let two := one+one
  let radix := one <<< shift.toNat
  let low := one <<< two.toNat
  let tag := BitVec.umod word low
  let body := word >>> two.toNat
  let first := BitVec.umod body radix
  let second := BitVec.umod (body >>> shift.toNat) radix
  (first,if tag=two then (second <<< two.toNat)+one else 0)

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobPopRAM -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof

def popJobCode : Program :=
  [.one 1,.add 2 1 1,.shl 3 1 2,.umod 4 7 3,.shr 7 7 2,
   .shl 5 1 12,.umod 6 7 5,.shr 7 7 12,.umod 7 7 5,.shl 7 7 2,
   .add 7 7 1,.shr 4 4 1,.mul 7 7 4]

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobPopCaller -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

def lemma92ProjectionJobPopCaller_popJobOps : List Assignment :=
  [⟨.one,1,0,0⟩,⟨.add,2,1,1⟩,⟨.shl,3,1,2⟩,⟨.mod,4,7,3⟩,⟨.shr,7,7,2⟩,
   ⟨.shl,5,1,12⟩,⟨.mod,6,7,5⟩,⟨.shr,7,7,12⟩,⟨.mod,7,7,5⟩,⟨.shl,7,7,2⟩,
   ⟨.add,7,7,1⟩,⟨.shr,4,4,1⟩,⟨.mul,7,7,4⟩]

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobPopWrite -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

def jobPopStoreOps : List Assignment :=
  [⟨.or,16,6,6⟩,⟨.or,15,7,7⟩,⟨.or,1,20,20⟩,⟨.or,2,21,21⟩,⟨.or,3,22,22⟩,⟨.or,4,23,23⟩]

def jobPopWriteCode : Program := popJobCode ++ jobPopStoreOps.map Assignment.instr ++ putFieldCode

structure JobPopWriteAt (P : Program) (entry : ℕ) : Prop where
  pop : ∀ j<13,P[entry+j]?=popJobCode[j]?
  args : ∀ j<6,P[entry+13+j]?=jobPopStoreOps[j]?.map Assignment.instr
  store : ∀ j<26,P[entry+19+j]?=putFieldCode[j]?

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobBankPop -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof

def jobBankAddressOps : List Assignment :=
  [⟨.or,1,20,20⟩,⟨.or,2,21,21⟩,⟨.or,3,22,22⟩,⟨.or,4,23,23⟩]

def jobBankPopCode : Program := jobBankAddressOps.map Assignment.instr ++ getFieldCode ++ jobPopWriteCode

structure JobBankPopAt (P : Program) (entry : ℕ) : Prop where
  address : ∀ j<4,P[entry+j]?=jobBankAddressOps[j]?.map Assignment.instr
  load : ∀ j<16,P[entry+4+j]?=getFieldCode[j]?
  update : JobPopWriteAt P (entry+20)

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobDispatchRAM -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

def jobDispatchCode (entry empty : ℕ) : Program := jobSearchCode entry (entry+46) empty ++ jobBankPopCode

structure JobDispatchAt (P : Program) (entry empty : ℕ) : Prop where
  search : JobSearchAt P entry (entry+46) empty
  pop : JobBankPopAt P (entry+46)

end ExactPatternStream.HashProof
end

/- Stage.ClogRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

def clogCode : Program :=
  [.one 1,.one 2,.sub 3 1 1,
   .sub 4 2 0,.bltz 4 6,.jmp 9,.add 2 2 2,.add 3 3 1,.jmp 3,.halt]

def lemma92ClogRAM_ClogLoop {w : ℕ} (c : Config w) (x j : ℕ) :=
  c.pc=3 ∧ (c.mem 0).toNat=x ∧ c.mem 1=1 ∧ c.mem 2=BitVec.ofNat w (2^j) ∧
    c.mem 3=BitVec.ofNat w j

end ExactPatternStream.MachineProof
end

/- Stage.ProjectionJobTerminal -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof

def jobTerminalOps : List Assignment :=
  [⟨.or,36,37,37⟩,⟨.or,37,16,16⟩,⟨.one,10,0,0⟩,⟨.add,10,10,10⟩,⟨.shr,12,23,10⟩]

def jobTerminalCode (frame scan : ℕ) : Program :=
  [.sub 35 34 17,.bltz 35 frame] ++ jobTerminalOps.map Assignment.instr ++ [.jmp scan]

structure JobTerminalAt (P : Program) (entry frame scan : ℕ) : Prop where
  sub : P[entry]?=some (.sub 35 34 17)
  test : P[entry+1]?=some (.bltz 35 frame)
  rotate : ∀ j<5,P[entry+2+j]?=jobTerminalOps[j]?.map Assignment.instr
  back : P[entry+7]?=some (.jmp scan)

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobHead -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

def jobKernelHead (entry frame empty : ℕ) : Program :=
  jobDispatchCode entry empty ++ jobTerminalCode frame entry

structure JobKernelHeadAt (P : Program) (entry frame empty : ℕ) : Prop where
  dispatch : JobDispatchAt P entry empty
  terminal : JobTerminalAt P (entry+111) frame entry

structure JobLoopRegs {w : ℕ} (c : Config w) (d q base origin frames p : ℕ) : Prop where
  shift : (c.mem 12).toNat=q
  depth : (c.mem 17).toNat=d
  word : (c.mem 21).toNat=w
  area : (c.mem 22).toNat=base
  stride : (c.mem 23).toNat=4*q+2
  originAt : (c.mem 30).toNat=origin
  framesAt : (c.mem 31).toNat=frames
  modulus : (c.mem 32).toNat=p

def jobKernelCells (w base origin d q : ℕ) : Finset ℕ :=
  Finset.range 38 ∪ Finset.Icc (base+origin/w) (base+(origin+d*(4*q+2))/w+1)

end ExactPatternStream.HashProof
end

/- Stage.ProjectionInteriorReturn -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

def frameTagOps : List Assignment := [⟨.one,35,0,0⟩,⟨.sub,35,17,35⟩]

def frameResumeOps : List Assignment :=
  [⟨.one,35,0,0⟩,⟨.add,35,35,35⟩,⟨.shr,12,27,35⟩,⟨.or,17,33,33⟩,
   ⟨.or,21,25,25⟩,⟨.or,22,26,26⟩,⟨.or,23,27,27⟩]

def frameTailCode (entry scan : ℕ) : Program :=
  frameTagOps.map Assignment.instr ++ [.bltz 35 (entry+4),.jmp (entry+43)] ++
    jobChildrenCode ++ frameResumeOps.map Assignment.instr ++ [.jmp scan]

structure JobFrameTailAt (P : Program) (entry scan : ℕ) : Prop where
  tag : ∀ j < 2,P[entry+j]?=frameTagOps[j]?.map Assignment.instr
  branch : P[entry+2]?=some (.bltz 35 (entry+4))
  bypass : P[entry+3]?=some (.jmp (entry+43))
  args : ∀ j < 13,P[entry+4+j]?=jobChildrenArgs[j]?.map Assignment.instr
  store : ∀ j < 26,P[entry+4+13+j]?=putFieldCode[j]?
  resume : ∀ j < 7,P[entry+43+j]?=frameResumeOps[j]?.map Assignment.instr
  jump : P[entry+43+7]?=some (.jmp scan)

structure FrameReturnRegs {w : ℕ} (c : Config w) (d q base jobs frames p i : ℕ) : Prop where
  word : (c.mem 25).toNat=w
  area : (c.mem 26).toNat=base
  stride : (c.mem 27).toNat=4*q+2
  jobsAt : (c.mem 30).toNat=jobs
  framesAt : (c.mem 31).toNat=frames
  modulus : (c.mem 32).toNat=p
  depth : (c.mem 33).toNat=d
  level : (c.mem 34).toNat=i

end ExactPatternStream.HashProof
end

/- Stage.HashReaderWords -/
section
namespace ExactPatternStream.HashProof
open ExactPatternStream DynBrooks MachineProof ImplementationProof

def bufferWords {w : ℕ} (xs : BitBuffer w) := (xs.val.length,bitsVal xs.val)

def parserWordStep {Q : Type} (w : ℕ) (emit : Q→ℕ→Q) (s : (ℕ×ℕ)×Q) (a : Bool) :
    (ℕ×ℕ)×Q :=
  let value := bitStep s.1.2 a
  if s.1.1+1< w then ((s.1.1+1,value),s.2) else ((0,0),emit s.2 value)

end ExactPatternStream.HashProof
end

/- Stage.HashReaderStageRAM -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof

def projectionStageCode : Program :=
  [.one 10,.sub 11 9 10,.bltz 11 13,.sub 11 11 10,.bltz 11 17,
   .mul 7 3 4,.add 7 7 1,.umod 7 7 6,.mul 8 3 5,.add 8 8 2,.umod 8 8 6,
   .sub 9 10 10,.jmp 21,
   .sub 1 10 10,.add 1 1 3,.one 9,.jmp 21,
   .sub 2 10 10,.add 2 2 3,.add 9 10 10,.jmp 21]

end ExactPatternStream.HashProof
end

/- Stage.HashReaderNumeric -/
section
namespace ExactPatternStream.HashProof
open ExactPatternStream

structure ProjectionFrame where
  alpha : ℕ
  beta : ℕ
  count : ℕ
  first : ℕ
  second : ℕ
  deriving DecidableEq, Repr

abbrev ProjectionWords := List ProjectionFrame × (ℕ×ℕ)

def coordinate (p x α a : ℕ) := (x*α+a)%p

def pushWords (p : ℕ) : ℕ → ProjectionWords → ℕ → ProjectionWords
  | 0,(_,q),x => ([],q.2,x)
  | _+1,([],q),x => ([],q.2,x)
  | n+1,(f::rest,q),x =>
    if f.count=0 then ({ f with count:=1,first:=x,second:=0 }::rest,q)
    else if f.count=1 then ({ f with count:=2,second:=x }::rest,q)
    else
      let st := pushWords p n (rest,q) (coordinate p x f.alpha f.first)
      let st' := pushWords p n st (coordinate p x f.beta f.second)
      ({ f with count:=0,first:=0,second:=0 }::st'.1,st'.2)

def flushWords (p : ℕ) : ℕ → ProjectionWords → ℕ×ℕ
  | 0,(_,q) => q
  | _+1,([],q) => q
  | n+1,(f::rest,q) =>
    let st := if f.count=0 then (rest,q) else pushWords p n (rest,q) f.first
    let st' := if f.count=2 then pushWords p n st f.second else st
    flushWords p n st'

def lemma92HashReaderNumeric_put {F : Type} (q : F×F) (x : F) := (q.2,x)
def lemma92HashReaderNumeric_frame {p : ℕ} (seed : ZMod p×ZMod p) : Pending (ZMod p) → ProjectionFrame
  | none => ⟨seed.1.val,seed.2.val,0,0,0⟩
  | some (a,none) => ⟨seed.1.val,seed.2.val,1,a.val,0⟩
  | some (a,some b) => ⟨seed.1.val,seed.2.val,2,a.val,b.val⟩

def encodeWords {p : ℕ} : (s : List (ZMod p×ZMod p)) →
    RoundState (ZMod p) (ZMod p×ZMod p) s.length → ProjectionWords
  | [],q => ([],q.1.val,q.2.val)
  | seed::rest,(f,st) =>
    let tail := encodeWords rest st
    (lemma92HashReaderNumeric_frame seed f :: tail.1,tail.2)

def initWords (s : List (ℕ×ℕ)) : ProjectionWords :=
  (s.map (fun p => ⟨p.1,p.2,0,0,0⟩),(0,0))

def projectionWords (p : ℕ) (s : List (ℕ×ℕ)) (xs : List ℕ) : ℕ×ℕ :=
  flushWords p s.length (xs.foldl (pushWords p s.length) (initWords s))

end ExactPatternStream.HashProof
end

/- Stage.HashReaderPhysical -/
section
namespace ExactPatternStream.HashProof
open DynBrooks

def frameAction (p : ℕ) (f : ProjectionFrame) (x : ℕ) : ProjectionFrame × List ℕ :=
  if f.count=0 then ({f with count:=1,first:=x,second:=0},[])
  else if f.count=1 then ({f with count:=2,second:=x},[])
  else ({f with count:=0,first:=0,second:=0},
    [coordinate p x f.alpha f.first,coordinate p x f.beta f.second])

def PendingAt {w : ℕ} (c : Config w) (f : ProjectionFrame) : Prop :=
  (c.mem 9).toNat=f.count ∧ (0 < f.count → (c.mem 1).toNat=f.first) ∧
    (f.count=2 → (c.mem 2).toNat=f.second)

def emittedAt {w : ℕ} (c : Config w) : List ℕ→Prop
  | [] => True
  | [a,b] => (c.mem 7).toNat=a ∧ (c.mem 8).toNat=b
  | _ => False

end ExactPatternStream.HashProof
end

/- Stage.HashReaderLayout -/
section
namespace ExactPatternStream.HashProof
open ExactPatternStream

structure ProjectionFrame.Fits (f : ProjectionFrame) (p : ℕ) : Prop where
  alpha_lt : f.alpha< p
  beta_lt : f.beta< p
  count_le : f.count≤2
  first_lt : f.first< p
  second_lt : f.second< p

end ExactPatternStream.HashProof
end

/- Stage.ProjectionFrameDecode -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof

def packedFrameValue (q : ℕ) (f : ProjectionFrame) : ℕ :=
  frameDigits q f.count f.first f.second f.alpha f.beta

def decodeFrameCode : Program :=
  [.one 13,.shl 14 13 12,.add 15 13 13,.shl 16 13 15,
   .umod 9 7 16,.shr 7 7 15,
   .umod 1 7 14,.shr 7 7 12,.umod 2 7 14,.shr 7 7 12,
   .umod 4 7 14,.shr 7 7 12,.umod 5 7 14,
   .sub 7 7 7,.add 3 22 7,.add 6 23 7]

end ExactPatternStream.HashProof
end

/- Stage.ProjectionFrameEncode -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof

def encodeFrameCode : Program :=
  [.one 10,.add 11 10 10,.shr 13 9 10,.mul 14 2 13,
   .add 13 9 10,.shr 13 13 10,.mul 13 1 13,
   .shl 15 5 12,.add 15 4 15,.shl 15 15 12,.add 15 14 15,
   .shl 15 15 12,.add 15 13 15,.shl 15 15 11,.add 15 9 15]

end ExactPatternStream.HashProof
end

/- Stage.StoreCharge -/
section
namespace ExactPatternStream.PackedRAM
open DynBrooks MachineProof

def destination {w : ℕ} (c : Config w) : Option Instr → Option ℕ
  | some (.one i) | some (.coin i) | some (.load i _) | some (.add i _ _)
  | some (.sub i _ _) | some (.mul i _ _) | some (.udiv i _ _) | some (.umod i _ _)
  | some (.band i _ _) | some (.bor i _ _) | some (.bxor i _ _) | some (.shl i _ _)
  | some (.shr i _ _) => some i
  | some (.store i _) => some (c.mem i).toNat
  | some (.read i) => match c.input with | [] => none | _::_ => some i
  | _ => none

def addresses {w : ℕ} (Q : Program) (c : Config w) : Finset ℕ :=
  (destination c Q[c.pc]?).toFinset

end ExactPatternStream.PackedRAM
end

/- Stage.PackedProjectionRound -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

def PackedRoundAt {w : ℕ} (c : Config w) (base offset q : ℕ) (f : ProjectionFrame) : Prop :=
  ∀ j<4*q+2, readBit c.mem base (offset+j)=(packedFrameValue q f).testBit j

def packedRoundCode : Program :=
  (getFieldCode ++ decodeFrameCode) ++ (projectionStageCode.map (offsetInstr 32))

def lemma92PackedProjectionRound_decoderWrites : Finset ℕ := {1,2,3,4,5,6,7,9,13,14,15,16}

def lemma92PackedProjectionRound_projectionWrites : Finset ℕ := {1,2,7,8,9,10,11}

attribute [local irreducible] DynBrooks.run

end ExactPatternStream.HashProof
end

/- Stage.PackedProjectionWriteback -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

def lemma92PackedProjectionWriteback_roundStoreArgs : Program :=
  [.bor 17 9 9,.bor 1 24 24,.bor 2 25 25,.bor 3 26 26,.bor 4 27 27,
   .bor 28 7 7,.bor 29 8 8]

def packedRoundStoreCode : Program :=
  encodeFrameCode ++ lemma92PackedProjectionWriteback_roundStoreArgs ++ putFieldCode

def lemma92PackedProjectionWriteback_encodeWrites : Finset ℕ := {10,11,13,14,15}

attribute [local irreducible] DynBrooks.run

end ExactPatternStream.HashProof
end

/- Stage.HashReaderDispatch -/
section
namespace ExactPatternStream.HashProof

structure ProjectionDispatch where
  frames : List ProjectionFrame
  out : ℕ×ℕ
  jobs : List (ℕ×ℕ)
  deriving DecidableEq

def dispatch (p : ℕ) (s : ProjectionDispatch) : ProjectionDispatch :=
  match s.jobs with
  | [] => s
  | (i,x)::more =>
    match s.frames.drop i with
    | [] => ⟨s.frames,(s.out.2,x),more⟩
    | f::tail =>
      let pre:=s.frames.take i
      if f.count=0 then ⟨pre++{f with count:=1,first:=x,second:=0}::tail,s.out,more⟩
      else if f.count=1 then ⟨pre++{f with count:=2,second:=x}::tail,s.out,more⟩
      else ⟨pre++{f with count:=0,first:=0,second:=0}::tail,s.out,
        (i+1,coordinate p x f.alpha f.first)::(i+1,coordinate p x f.beta f.second)::more⟩

end ExactPatternStream.HashProof
end

/- Stage.PackedProjectionUpdate -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

def packedRoundUpdateCode : Program :=
  packedRoundCode ++ packedRoundStoreCode.map (offsetInstr 53)

def carriedAt {w : ℕ} (d : Config w) : List ℕ → Prop
  | [] => True
  | [a,b] => (d.mem 28).toNat=a ∧ (d.mem 29).toNat=b
  | _ => False

attribute [local irreducible] DynBrooks.run

end ExactPatternStream.HashProof
end

/- Stage.ProjectionFrameJobDriver -/
section
namespace ExactPatternStream.HashProof

def projectionFrameLane (p : Nat) : ProjectionLane ProjectionWords := fun s i x =>
  match s.1.drop i with
  | [] => ((s.1,(s.2.2,x)),none)
  | frame::later =>
    let (next,send) := frameAction p frame x
    ((s.1.take i ++ next::later,s.2),match send with
      | y::z::_ => some (y,z)
      | _ => none)

def frameDispatchOf (s : ProjectionJobs ProjectionWords) : ProjectionDispatch :=
  ⟨s.state.1,s.state.2,s.pending⟩

end ExactPatternStream.HashProof
end

/- Stage.ProjectionFrameBank -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

def FrameBankAt {w : Nat} (c : Config w) (base origin q : Nat) (fs : List ProjectionFrame) : Prop :=
  ∀ i f, fs[i]?=some f → PackedRoundAt c base (origin+i*(4*q+2)) q f

def lemma92ProjectionFrameBank_projectionQuiet : Instr→Bool
  | .read _ | .write _ | .coin _ => false
  | _ => true

end ExactPatternStream.HashProof
end

/- Stage.ProjectionFrameCallSetup -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

def projectionFrameArgs : List Assignment :=
  [⟨.or,33,17,17⟩,⟨.one,10,0,0⟩,⟨.add,10,10,10⟩,⟨.shr,12,23,10⟩,
   ⟨.sub,24,20,30⟩,⟨.add,24,31,24⟩,
   ⟨.or,25,21,21⟩,⟨.or,26,22,22⟩,⟨.or,27,23,23⟩,
   ⟨.or,1,24,24⟩,⟨.or,2,25,25⟩,⟨.or,3,26,26⟩,⟨.or,4,27,27⟩,
   ⟨.or,22,16,16⟩,⟨.or,23,32,32⟩]

end ExactPatternStream.HashProof
end

/- Stage.ProjectionFrameCall -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

def frameCallCode (entry : Nat) : Program :=
  (projectionFrameArgs.map Assignment.instr) ++ packedRoundUpdateCode.map (offsetInstr (entry+15))

structure FrameCallAt (P : Program) (entry : Nat) : Prop where
  args : ∀ j < projectionFrameArgs.length,P[entry+j]?=projectionFrameArgs[j]?.map Assignment.instr
  kernel : AtBoundary P packedRoundUpdateCode (entry+15) packedRoundUpdateCode.length

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobInterior -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

structure PoppedJobRegs {w : ℕ} (c : Config w) (d q base jobOrigin frameOrigin p i x : ℕ) : Prop where
  value : (c.mem 16).toNat=x
  depth : (c.mem 17).toNat=d
  address : (c.mem 20).toNat=jobOrigin+i*(4*q+2)
  word : (c.mem 21).toNat=w
  area : (c.mem 22).toNat=base
  stride : (c.mem 23).toNat=4*q+2
  originAt : (c.mem 30).toNat=jobOrigin
  framesAt : (c.mem 31).toNat=frameOrigin
  modulus : (c.mem 32).toNat=p
  level : (c.mem 34).toNat=i

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobStart -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

def jobStartOps : List Assignment :=
  [⟨.or,19,12,12⟩,⟨.one,10,0,0⟩,⟨.add,11,10,10⟩,⟨.shl,15,16,11⟩,⟨.add,15,15,10⟩,
   ⟨.or,1,30,30⟩,⟨.or,2,21,21⟩,⟨.or,3,22,22⟩,⟨.or,4,23,23⟩]

def jobStartCode (scan : ℕ) : Program :=
  jobStartOps.map Assignment.instr ++ putFieldCode ++ [.bor 12 19 19,.jmp scan]

structure JobStartAt (P : Program) (entry scan : ℕ) : Prop where
  args : ∀ j<9,P[entry+j]?=jobStartOps[j]?.map Assignment.instr
  store : ∀ j<26,P[entry+9+j]?=putFieldCode[j]?
  restore : P[entry+35]?=some (.bor 12 19 19)
  back : P[entry+36]?=some (.jmp scan)

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobHeap -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

def ProjectionBanksApart (d q frames jobs : ℕ) : Prop :=
  frames+d*(4*q+2)≤ jobs ∨ jobs+(d+1)*(4*q+2)≤ frames

def ProjectionBankFrame {w : ℕ} (d q base jobs frames : ℕ) (c z : Config w) : Prop :=
  ∀ j, (j < jobs ∨ jobs+(d+1)*(4*q+2) ≤ j) → (j < frames ∨ frames+d*(4*q+2) ≤ j) →
    readBit z.mem base j=readBit c.mem base j

structure ProjectionJobHeap {w : ℕ} (c : Config w) (d q base jobs frames p : ℕ)
    (s : ProjectionJobs ProjectionWords) : Prop where
  regs : JobLoopRegs c d q base jobs frames p
  frameBank : FrameBankAt c base frames q s.state.1
  jobBank : HeaderImage c base jobs (packedJobBankImage d q s.pending)
  first : (c.mem 36).toNat=s.state.2.1
  second : (c.mem 37).toNat=s.state.2.2
  length : s.state.1.length=d
  fits : ∀ f∈s.state.1,f.Fits p
  invariant : JobInvariant d p s

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobDrain -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

def ProjectionInteriorBitsCycle {w : ℕ} (P : Program) (ω : ℕ→BitVec w)
    (d q base jobs frames p entry : ℕ) (arena : Finset ℕ) : Prop :=
  ∀ (c : Config w) (fs : List ProjectionFrame) (out : ℕ×ℕ) (i x : ℕ) (more : List (ℕ×ℕ)),
    c.pc=entry → i< d → ProjectionJobHeap c d q base jobs frames p ⟨(fs,out),(i,x)::more⟩ →
    ∃ t,let z:=run P ω c t
      z.pc=entry ∧ ProjectionJobHeap z d q base jobs frames p
        (projectionJobStep d (projectionFrameLane p) ⟨(fs,out),(i,x)::more⟩) ∧
      z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧ ProjectionBankFrame d q base jobs frames c z ∧ z.written⊆c.written∪arena

end ExactPatternStream.HashProof
end

/- Stage.WriteFootprintFrame -/
section
namespace ExactPatternStream.PackedRAM
open DynBrooks MachineProof

def withPriorWrites {w : ℕ} (cells : Finset ℕ) (c : Config w) : Config w :=
  {c with written := c.written ∪ cells}

end ExactPatternStream.PackedRAM
end

/- Stage.ProjectionPushRAM -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

def projectionPushCode (entry done : ℕ) : Program :=
  jobStartCode (entry+37) ++ jobKernelHead (entry+37) (entry+156) done ++
    frameCallCode (entry+156) ++ frameTailCode (entry+272) (entry+37)

structure ProjectionPushAt (P : Program) (entry done : ℕ) : Prop where
  start : JobStartAt P entry (entry+37)
  head : JobKernelHeadAt P (entry+37) (entry+156) done
  frame : FrameCallAt P (entry+156)
  tail : JobFrameTailAt P (entry+272) (entry+37)

end ExactPatternStream.HashProof
end

/- Stage.ProjectionParserRoute -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

def projectionBitOps : List Assignment :=
  [⟨.one,53,0,0⟩,⟨.add,51,51,51⟩,⟨.add,51,51,52⟩,⟨.add,50,50,53⟩,
   ⟨.sub,54,12,53⟩,⟨.sub,55,50,54⟩]

def projectionBitEmitOps : List Assignment := [⟨.or,16,51,51⟩,⟨.sub,50,53,53⟩,⟨.or,51,50,50⟩]

def projectionBitCode (entry done : ℕ) : Program :=
  projectionBitOps.map Assignment.instr ++ [.bltz 55 done] ++
    projectionBitEmitOps.map Assignment.instr ++ projectionPushCode (entry+10) done

structure ProjectionBitAt (Q : Program) (entry done : ℕ) : Prop where
  readBit : ∀ j < 6,Q[entry+j]?=projectionBitOps[j]?.map Assignment.instr
  test : Q[entry+6]?=some (.bltz 55 done)
  emit : ∀ j < 3,Q[entry+7+j]?=projectionBitEmitOps[j]?.map Assignment.instr
  push : ProjectionPushAt Q (entry+10) done

def projectionBitCells : Finset ℕ := {16,50,51,53,54,55}

end ExactPatternStream.HashProof
end

/- Stage.ProjectionParserPush -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

abbrev ProjectionParserWords := (ℕ×ℕ)×ProjectionWords

def projectionParserStep (b d : ℕ) : ProjectionParserWords → Bool → ProjectionParserWords :=
  parserWordStep (hashQ b-1) (fun st y=> pushWords (hashPrime b) d st (y%hashPrime b))

structure ProjectionParserAt {w : ℕ} (c : Config w) (d b base jobs frames : ℕ) (s : ProjectionParserWords) : Prop where
  heap : ProjectionJobHeap c d (hashQ b) base jobs frames (hashPrime b) ⟨s.2,[]⟩
  count : (c.mem 50).toNat=s.1.1
  value : (c.mem 51).toNat=s.1.2
  countBound : s.1.1 < hashQ b-1
  valueBound : s.1.2 < 2^s.1.1

structure ProjectionLimits (w d b base jobs frames : ℕ) : Prop where
  apart : ProjectionBanksApart d (hashQ b) frames jobs
  ordinary : 4 ≤ b
  wide : 4*hashQ b+2 ≤ w
  safe : 56 ≤ base
  mulFit : hashPrime b*hashPrime b ≤ 2^w
  countFit : 2*(d+1) < 2^w
  endJobs : jobs+d*(4*hashQ b+2) < 2^w
  jobCap : base+(jobs+d*(4*hashQ b+2))/w+1 < 2^w
  endFrames : frames+d*(4*hashQ b+2) < 2^w
  frameCap : base+(frames+d*(4*hashQ b+2))/w+1 < 2^w

def projectionParserCells (w base jobs frames d q : ℕ) : Finset ℕ :=
  projectionBitCells ∪ (jobKernelCells w base jobs d q ∪ jobKernelCells w base frames d q)

end ExactPatternStream.HashProof
end

/- Stage.ProjectionSavedDigits -/
section
namespace ExactPatternStream.HashProof
open DynBrooks CounterProof

def projectionSavedWord (q : Nat) (s : ProjectionParserWords) : Nat :=
  s.2.2.1+2^q*(s.2.2.2+2^q*(s.1.1+2^q*s.1.2))

structure SavedProjectionAt {w : Nat} (c : Config w) (d b base jobs frames : Nat) (s : ProjectionParserWords) : Prop where
  regs : JobLoopRegs c d (hashQ b) base jobs frames (hashPrime b)
  frameBank : FrameBankAt c base frames (hashQ b) s.2.1
  jobBank : PackedRAM.HeaderImage c base jobs (packedJobBankImage d (hashQ b) [])
  length : s.2.1.length=d
  fits : ∀ f∈s.2.1,f.Fits (hashPrime b)
  first : s.2.2.1 < 2^hashQ b
  second : s.2.2.2 < 2^hashQ b
  countBound : s.1.1 < hashQ b-1
  valueBound : s.1.2 < 2^s.1.1
  controls : SlotsAt c.mem base (frames+d*(4*hashQ b+2)) (4*hashQ b) [projectionSavedWord (hashQ b) s]

end ExactPatternStream.HashProof
end

/- Stage.ProjectionLabelPause -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof

def pauseLabelArgs : List Assignment :=
  [⟨.mul,1,17,23⟩,⟨.add,1,31,1⟩,⟨.or,2,21,21⟩,⟨.or,3,22,22⟩,
   ⟨.one,8,0,0⟩,⟨.add,8,8,8⟩,⟨.sub,4,23,8⟩,⟨.or,19,12,12⟩,
   ⟨.shl,15,51,12⟩,⟨.add,15,15,50⟩,⟨.shl,15,15,12⟩,⟨.add,15,15,37⟩,
   ⟨.shl,15,15,12⟩,⟨.add,15,15,36⟩]

def pauseLabelCode : Program := pauseLabelArgs.map Assignment.instr ++ putFieldCode ++ [.bor 12 19 19]

def pauseLabelCells (base offset w : Nat) : Finset Nat :=
  insert 12 (regCells pauseLabelArgs ∪ putFieldCells base offset w)

structure PauseLabelAt (P : Program) (entry : Nat) : Prop where
  args : ∀ j < 14,P[entry+j]?=pauseLabelArgs[j]?.map Assignment.instr
  store : ∀ j < 26,P[entry+14+j]?=putFieldCode[j]?
  restore : P[entry+40]?=some (.bor 12 19 19)

end ExactPatternStream.HashProof
end

/- Stage.ProjectionLabelResume -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof

def resumeLabelArgs : List Assignment :=
  [⟨.or,56,37,37⟩,⟨.or,57,46,46⟩,⟨.mul,1,17,23⟩,⟨.add,1,31,1⟩,
   ⟨.or,2,21,21⟩,⟨.or,3,22,22⟩,⟨.one,8,0,0⟩,⟨.add,8,8,8⟩,⟨.sub,4,23,8⟩]

def resumeLabelDecode : List Assignment :=
  [⟨.one,14,0,0⟩,⟨.shl,14,14,12⟩,⟨.mod,36,7,14⟩,⟨.shr,7,7,12⟩,
   ⟨.mod,37,7,14⟩,⟨.shr,7,7,12⟩,⟨.mod,50,7,14⟩,⟨.shr,7,7,12⟩,⟨.or,51,7,7⟩]

def resumeLabelCode : Program := resumeLabelArgs.map Assignment.instr ++ getFieldCode ++ resumeLabelDecode.map Assignment.instr

def resumeLabelCells := regCells resumeLabelArgs ∪ getFieldCells ∪ regCells resumeLabelDecode

structure ResumeLabelAt (P : Program) (entry : Nat) : Prop where
  args : ∀ j < 9,P[entry+j]?=resumeLabelArgs[j]?.map Assignment.instr
  load : ∀ j < 16,P[entry+9+j]?=getFieldCode[j]?
  decode : ∀ j < 9,P[entry+25+j]?=resumeLabelDecode[j]?.map Assignment.instr

end ExactPatternStream.HashProof
end

/- Stage.ProjectionWordLoop -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

def projectionWordCount : List Assignment := [⟨.one,53,0,0⟩,⟨.sub,54,57,53⟩]

def projectionWordSelect : List Assignment :=
  [⟨.or,57,54,54⟩,⟨.shr,52,56,57⟩,⟨.and,52,52,53⟩]

def projectionWordCode (entry done : ℕ) : Program :=
  projectionWordCount.map Assignment.instr ++ [.bltz 54 done] ++
    projectionWordSelect.map Assignment.instr ++ projectionBitCode (entry+6) entry

structure ProjectionWordAt (P : Program) (entry done : ℕ) : Prop where
  count : ∀ j < 2,P[entry+j]?=projectionWordCount[j]?.map Assignment.instr
  test : P[entry+2]?=some (.bltz 54 done)
  pick : ∀ j < 3,P[entry+3+j]?=projectionWordSelect[j]?.map Assignment.instr
  parse : ProjectionBitAt P (entry+6) entry

def projectionWordCells : Finset ℕ := {52,53,54,57}

end ExactPatternStream.HashProof
end

/- Stage.ProjectionCallbackContinue -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM SoundProof

def projectionCallbackContinueCode (entry : Nat) : Program :=
  resumeLabelCode ++ projectionWordCode (entry+34) (entry+373) ++ pauseLabelCode

structure ProjectionCallbackContinueAt (P : Program) (entry : Nat) : Prop where
  resume : ResumeLabelAt P entry
  word : ProjectionWordAt P (entry+34) (entry+373)
  pause : PauseLabelAt P (entry+373)

def projectionContinueCells (w b base jobs frames d : Nat) : Finset Nat :=
  resumeLabelCells∪(projectionWordCells∪projectionParserCells w base jobs frames d (hashQ b))∪
    pauseLabelCells base (frames+d*(4*hashQ b+2)) w

end ExactPatternStream.HashProof
end

/- Stage.ProjectionFlushValues -/
section
namespace ExactPatternStream.HashProof

def flushFrameInputs (f : ProjectionFrame) : List Nat :=
  if f.count=0 then [] else if f.count=2 then [f.first,f.second] else [f.first]

def flushFrameJobs (f : ProjectionFrame) : List (Nat×Nat) :=
  (flushFrameInputs f).map (fun x=>(0,x))

end ExactPatternStream.HashProof
end

/- Stage.ProjectionFlushFrameLoad -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof

def flushLoadArgs : List Assignment :=
  [⟨.or,1,31,31⟩,⟨.or,2,21,21⟩,⟨.or,3,22,22⟩,⟨.or,4,23,23⟩]

def flushMoveOps : List Assignment :=
  [⟨.one,8,0,0⟩,⟨.add,9,8,8⟩,⟨.add,10,9,9⟩,⟨.mod,10,7,10⟩,
   ⟨.mul,10,10,12⟩,⟨.add,10,10,9⟩,⟨.shl,10,8,10⟩,⟨.mod,15,7,10⟩,
   ⟨.or,19,12,12⟩,⟨.sub,17,17,8⟩,⟨.add,31,31,23⟩,
   ⟨.or,1,30,30⟩,⟨.or,2,21,21⟩,⟨.or,3,22,22⟩,⟨.or,4,23,23⟩]

end ExactPatternStream.HashProof
end

/- Stage.ProjectionFlushTransfer -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

def flushTransferCode : Program :=
  flushLoadArgs.map Assignment.instr ++ getFieldCode ++ flushMoveOps.map Assignment.instr ++ putFieldCode ++ [.bor 12 19 19]

structure FlushTransferAt (P : Program) (entry : Nat) : Prop where
  setup : ∀ j < 4,P[entry+j]?=flushLoadArgs[j]?.map Assignment.instr
  load : ∀ j < 16,P[entry+4+j]?=getFieldCode[j]?
  move : ∀ j < 15,P[entry+20+j]?=flushMoveOps[j]?.map Assignment.instr
  put : ∀ j < 26,P[entry+35+j]?=putFieldCode[j]?
  restore : P[entry+61]?=some (.bor 12 19 19)

end ExactPatternStream.HashProof
end

/- Stage.ProjectionFlushLoop -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

def flushGuardOps : List Assignment := [⟨.one,9,0,0⟩,⟨.sub,10,17,9⟩]

def flushProjectionCode (entry done : Nat) : Program :=
  flushGuardOps.map Assignment.instr ++ [.bltz 10 done] ++ flushTransferCode ++
  jobKernelHead (entry+65) (entry+184) entry ++ frameCallCode (entry+184) ++ frameTailCode (entry+300) (entry+65)

structure FlushProjectionAt (P : Program) (entry done : Nat) : Prop where
  test : ∀ j < 2,P[entry+j]?=flushGuardOps[j]?.map Assignment.instr
  branch : P[entry+2]?=some (.bltz 10 done)
  transfer : FlushTransferAt P (entry+3)
  head : JobKernelHeadAt P (entry+65) (entry+184) entry
  frame : FrameCallAt P (entry+184)
  tail : JobFrameTailAt P (entry+300) (entry+65)

end ExactPatternStream.HashProof
end

/- Stage.StackLabelDecode -/
section
namespace ExactPatternStream.MachineProof
open SoundProof DynBrooks

def positiveCounterOps : List Assignment :=
  [⟨.one,14,0,0⟩,⟨.shl,15,14,38⟩,⟨.shr,16,37,14⟩,
   ⟨.mod,11,16,15⟩,⟨.shr,10,16,38⟩,⟨.mod,10,10,23⟩]

end ExactPatternStream.MachineProof
end

/- Stage.ParentHashWord -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof SoundProof PackedRAM

def shortChildHashOps : List Assignment := [⟨.shl,41,41,4⟩,⟨.add,41,41,37⟩]

def shortHashEndOps : List Assignment := [⟨.shl,41,41,5⟩]

def pairHashEndOps : List Assignment :=
  [⟨.one,14,0,0⟩,⟨.shl,16,14,4⟩,⟨.mod,10,7,16⟩,⟨.mod,11,8,16⟩,
   ⟨.shl,41,10,4⟩,⟨.add,41,41,11⟩,⟨.shl,41,41,5⟩]

end ExactPatternStream.HashProof
end

/- Stage.HashReaderExecutable -/
section
namespace ExactPatternStream.HashProof
open ExactPatternStream

def lemma92HashReaderExecutable_parserImage {w : ℕ} {Q : Type} (z : BitBuffer w×Q) := (bufferWords z.1,z.2)

def bitHashWords (L b p : ℕ) (s : List (ℕ×ℕ)) (x : List Bool) : List Bool :=
  if L≤ b then x++List.replicate (b-L) false else if b≤3 then List.replicate b false else
    let w:=hashQ b-1
    let step:=parserWordStep w (fun st z => pushWords p s.length st (z%p))
    let start:=((0,0),initWords s)
    let last:=(List.replicate (hashBlocks L b*w-L) false).foldl step (x.foldl step start)
    let q:=flushWords p s.length last.2
    natBits (hashQ b) q.1 ++ natBits (hashQ b) q.2 ++ List.replicate (b-2*hashQ b) false

end ExactPatternStream.HashProof
end

/- Stage.ProjectionSlotHash -/
section
namespace ExactPatternStream.HashProof

def slotHashPush (p : Nat) (st : ProjectionWords) (x : Nat) : ProjectionWords :=
  let d := st.1.length
  (projectionSlotRun d (projectionFrameLane p) (jobTicket d 0)
    (jobSlotsOf (⟨st,[(0,x)]⟩ : ProjectionJobs ProjectionWords))).state

def slotHashFlush (p : Nat) : Nat → ProjectionWords → Nat×Nat
  | 0,(_,out) => out
  | _+1,([],out) => out
  | d+1,(f::fs,out) =>
    let a := if f.count=0 then (fs,out) else slotHashPush p (fs,out) f.first
    let b := if f.count=2 then slotHashPush p a f.second else a
    slotHashFlush p d b

def slotHashWords (L b p : Nat) (seed : List (Nat×Nat)) (xs : List Bool) : List Bool :=
  if L ≤ b then xs++List.replicate (b-L) false else if b ≤ 3 then List.replicate b false else
    let w := hashQ b-1
    let step := parserWordStep w (fun st x=> slotHashPush p st (x%p))
    let bits := xs++List.replicate (hashBlocks L b*w-L) false
    let last := bits.foldl step ((0,0),initWords seed)
    let final := slotHashFlush p seed.length last.2
    natBits (hashQ b) final.1 ++ natBits (hashQ b) final.2 ++ List.replicate (b-2*hashQ b) false

end ExactPatternStream.HashProof
end

/- Stage.FlushedParentHash -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof

def slotReaderFinalPair (L b p : ℕ) (seeds : List (ℕ×ℕ)) (key : List Bool) : ℕ×ℕ :=
  let width := hashQ b-1
  let step := parserWordStep width (fun st digit=> slotHashPush p st (digit%p))
  let start := ((0,0),initWords seeds)
  let bits := key++List.replicate (hashBlocks L b*width-L) false
  let last := bits.foldl step start
  slotHashFlush p seeds.length last.2

end ExactPatternStream.HashProof
end

/- Stage.ProjectionHeapHashEnd -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof

def heapHashEndArgs : List Assignment :=
  [⟨.or,7,36,36⟩,⟨.or,8,37,37⟩,⟨.or,4,12,12⟩,⟨.add,5,4,4⟩,⟨.sub,5,45,5⟩]

def heapHashEndCode : Program := (heapHashEndArgs++pairHashEndOps).map Assignment.instr

structure HeapHashEndAt (P : Program) (entry : Nat) : Prop where
  args : ∀ j < 5,P[entry+j]?=heapHashEndArgs[j]?.map Assignment.instr
  finish : ∀ j < 7,P[entry+5+j]?=pairHashEndOps[j]?.map Assignment.instr

end ExactPatternStream.HashProof
end

/- Stage.ProjectionFlushPublish -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

def parsedHashState (L b p : Nat) (seeds : List (Nat×Nat)) (key : List Bool) : ProjectionWords :=
  let width:=hashQ b-1
  let step:=parserWordStep width (fun st digit=> pushWords p seeds.length st (digit%p))
  ((key++List.replicate (hashBlocks L b*width-L) false).foldl step ((0,0),initWords seeds)).2

end ExactPatternStream.HashProof
end

/- Stage.ProjectionParserPadding -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

def projectionPadOps : List Assignment :=
  [⟨.one,53,0,0⟩,⟨.sub,54,12,53⟩,⟨.sub,57,54,50⟩,⟨.mod,57,57,54⟩,⟨.sub,56,53,53⟩]

def projectionPadCode (entry done : ℕ) : Program :=
  projectionPadOps.map Assignment.instr ++ projectionWordCode (entry+5) done

structure ProjectionPadAt (Q : Program) (entry done : ℕ) : Prop where
  setup : ∀ j < 5,Q[entry+j]?=projectionPadOps[j]?.map Assignment.instr
  loop : ProjectionWordAt Q (entry+5) done

end ExactPatternStream.HashProof
end

/- Stage.ProjectionParsedHashReturn -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

def projectionHashReturnCode (entry : Nat) : Program :=
  projectionPadCode entry (entry+344) ++ flushProjectionCode (entry+344) (entry+695) ++ heapHashEndCode

structure ProjectionHashReturnAt (P : Program) (entry : Nat) : Prop where
  padding : ProjectionPadAt P entry (entry+344)
  flush : FlushProjectionAt P (entry+344) (entry+695)
  finish : HeapHashEndAt P (entry+695)

end ExactPatternStream.HashProof
end

/- Stage.ProjectionLabelReturn -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof SoundProof PackedRAM

def projectionLastLabelCode (entry : Nat) : Program :=
  projectionWordCode entry (entry+339) ++ projectionHashReturnCode (entry+339)

structure ProjectionLastLabelAt (P : Program) (entry : Nat) : Prop where
  label : ProjectionWordAt P entry (entry+339)
  finish : ProjectionHashReturnAt P (entry+339)

end ExactPatternStream.HashProof
end

/- Stage.ProjectionCallbackHashReturn -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof SoundProof PackedRAM

def projectionCallbackEndCode (entry : Nat) : Program :=
  resumeLabelCode++projectionLastLabelCode (entry+34)

structure ProjectionCallbackEndAt (P : Program) (entry : Nat) : Prop where
  resume : ResumeLabelAt P entry
  last : ProjectionLastLabelAt P (entry+34)

end ExactPatternStream.HashProof
end

/- Stage.ProjectionGroupRun -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM SoundProof

def projectionEndCells (w b base jobs frames d : Nat) :=
  resumeLabelCells∪insert 41 (insert 56 (projectionWordCells∪projectionParserCells w base jobs frames d (hashQ b)))

def projectionGroupCells (w b base jobs frames d : Nat) :=
  ({37,58,59} : Finset Nat)∪projectionContinueCells w b base jobs frames d∪projectionEndCells w b base jobs frames d

end ExactPatternStream.HashProof
end

/- Stage.FirstLearnedGroupDispatch -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof

def replayDispatchOps : List Assignment :=
  [⟨.one,59,0,0⟩,⟨.div,37,59,58⟩,⟨.sub,58,58,59⟩,⟨.sub,59,40,39⟩,
   ⟨.mul,37,37,59⟩,⟨.add,37,39,37⟩,⟨.one,59,0,0⟩,⟨.sub,59,58,59⟩]

def replayGroupCode (entry : Nat) : Program :=
  replayDispatchOps.map Assignment.instr ++ [.bltz 59 (entry+424)] ++
    projectionCallbackContinueCode (entry+9) ++ [.jmp entry] ++ projectionCallbackEndCode (entry+424)

structure ReplayGroupAt (P : Program) (entry : Nat) : Prop where
  dispatch : ∀ j < 8,P[entry+j]?=replayDispatchOps[j]?.map Assignment.instr
  test : P[entry+8]?=some (.bltz 59 (entry+424))
  more : ProjectionCallbackContinueAt P (entry+9)
  back : P[entry+423]?=some (.jmp entry)
  last : ProjectionCallbackEndAt P (entry+424)

end ExactPatternStream.HashProof
end

/- Stage.FirstLearnedGroupHash -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM SoundProof

def learnedGroupCode (entry : ℕ) : Program :=
  projectionCallbackContinueCode entry ++ replayGroupCode (entry+414)

structure LearnedGroupAt (P : Program) (entry : ℕ) : Prop where
  head : ProjectionCallbackContinueAt P entry
  rest : ReplayGroupAt P (entry+414)

end ExactPatternStream.HashProof
end

/- Stage.ProjectionSeedRead -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof

def ProjectionSeedsAt {w d : ℕ} (c : Config w) (base origin q : ℕ) (row : Fin d→ℕ×ℕ) : Prop :=
  ∀ j< q*(2*d),readBit c.mem base (origin+j)=counterSeedBit row q j

def projectionSeedPair (q : ℕ) (z : ℕ×ℕ) : ℕ := 2^q*z.2+z.1

end ExactPatternStream.HashProof
end

/- Stage.ProjectionSeedSlot -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

def seedLoadArgs : List Assignment :=
  [⟨.or,1,18,18⟩,⟨.or,2,21,21⟩,⟨.or,3,22,22⟩,⟨.add,4,12,12⟩]

def seedStoreArgs : List Assignment :=
  [⟨.one,10,0,0⟩,⟨.add,11,10,10⟩,⟨.add,14,4,11⟩,⟨.shl,15,7,14⟩,
   ⟨.or,1,19,19⟩,⟨.or,2,21,21⟩,⟨.or,3,22,22⟩,⟨.or,4,23,23⟩]

def seedSlotCode : Program :=
  seedLoadArgs.map Assignment.instr ++ getFieldCode ++ seedStoreArgs.map Assignment.instr ++ putFieldCode

structure SeedSlotAt (P : Program) (entry : ℕ) : Prop where
  args : ∀ j<4,P[entry+j]?=seedLoadArgs[j]?.map Assignment.instr
  read : ∀ j<16,P[entry+4+j]?=getFieldCode[j]?
  setup : ∀ j<8,P[entry+20+j]?=seedStoreArgs[j]?.map Assignment.instr
  store : ∀ j<26,P[entry+28+j]?=putFieldCode[j]?

def initialProjectionFrame (z : ℕ×ℕ) : ProjectionFrame := ⟨z.1,z.2,0,0,0⟩

end ExactPatternStream.HashProof
end

/- Stage.ProjectionSeedClear -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

def seedClearArgs : List Assignment :=
  [⟨.sub,15,15,15⟩,⟨.or,1,20,20⟩,⟨.or,2,21,21⟩,⟨.or,3,22,22⟩,⟨.or,4,23,23⟩]

def seedClearCode : Program := seedClearArgs.map Assignment.instr ++ putFieldCode

structure SeedClearAt (P : Program) (entry : ℕ) : Prop where
  args : ∀ j<5,P[entry+j]?=seedClearArgs[j]?.map Assignment.instr
  store : ∀ j<26,P[entry+5+j]?=putFieldCode[j]?

end ExactPatternStream.HashProof
end

/- Stage.ProjectionSeedControl -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

def seedBeginOps : List Assignment :=
  [⟨.or,18,24,24⟩,⟨.or,19,31,31⟩,⟨.or,20,30,30⟩,
   ⟨.sub,33,17,17⟩,⟨.sub,36,17,17⟩,⟨.sub,37,17,17⟩]

def seedChooseOps : List Assignment :=
  [⟨.one,10,0,0⟩,⟨.add,10,10,10⟩,⟨.shr,12,23,10⟩,⟨.sub,35,33,17⟩]

def seedNextOps : List Assignment :=
  [⟨.one,10,0,0⟩,⟨.add,11,10,10⟩,⟨.shr,12,23,11⟩,⟨.add,35,12,12⟩,
   ⟨.add,18,18,35⟩,⟨.add,19,19,23⟩,⟨.add,20,20,23⟩,⟨.add,33,33,10⟩]

def seedChooseCode (body done : ℕ) : Program :=
  seedChooseOps.map Assignment.instr ++ [.bltz 35 body,.jmp done]

def seedNextCode (loop : ℕ) : Program := seedNextOps.map Assignment.instr ++ [.jmp loop]

def seedInitLoop (loop done : ℕ) : Program := seedClearCode ++ seedChooseCode (loop+37) done ++
  seedSlotCode ++ seedNextCode loop

def projectionSeedInitCode (entry done : ℕ) : Program := seedBeginOps.map Assignment.instr ++ seedInitLoop (entry+6) done

structure SeedChooseAt (P : Program) (entry body done : ℕ) : Prop where
  args : ∀ j<4,P[entry+j]?=seedChooseOps[j]?.map Assignment.instr
  branch : P[entry+4]?=some (.bltz 35 body)
  finish : P[entry+5]?=some (.jmp done)

structure SeedNextAt (P : Program) (entry loop : ℕ) : Prop where
  args : ∀ j<8,P[entry+j]?=seedNextOps[j]?.map Assignment.instr
  back : P[entry+8]?=some (.jmp loop)

structure SeedLoopAt (P : Program) (loop done : ℕ) : Prop where
  clear : SeedClearAt P loop
  choose : SeedChooseAt P (loop+31) (loop+37) done
  frameSlot : SeedSlotAt P (loop+37)
  next : SeedNextAt P (loop+91) loop

structure ProjectionSeedInitAt (P : Program) (entry done : ℕ) : Prop where
  beginOps : ∀ j<6,P[entry+j]?=seedBeginOps[j]?.map Assignment.instr
  loop : SeedLoopAt P (entry+6) done

structure SeedInitRegs {w : ℕ} (c : Config w) (d q base seeds frames jobs p i : ℕ) : Prop where
  depth : (c.mem 17).toNat=d
  seedOffset : (c.mem 18).toNat=seeds+q*(2*i)
  frameOffset : (c.mem 19).toNat=frames+i*(4*q+2)
  jobOffset : (c.mem 20).toNat=jobs+i*(4*q+2)
  word : (c.mem 21).toNat=w
  area : (c.mem 22).toNat=base
  stride : (c.mem 23).toNat=4*q+2
  jobBase : (c.mem 30).toNat=jobs
  frameBase : (c.mem 31).toNat=frames
  modulus : (c.mem 32).toNat=p
  current : (c.mem 33).toNat=i
  zeroFst : (c.mem 36).toNat=0
  zeroSnd : (c.mem 37).toNat=0

end ExactPatternStream.HashProof
end

/- Stage.ProjectionSeedPrefix -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof

def BitRangesApart (a n b m : ℕ) : Prop := a+n≤ b ∨ b+m≤ a

structure SeedPrefix {w d : ℕ} (c : Config w) (base seeds frames jobs q : ℕ)
    (row : Fin d→ℕ×ℕ) (frameCount jobCount : ℕ) : Prop where
  retained : ProjectionSeedsAt c base seeds q row
  frameAt : ∀ r : Fin d,r.val< frameCount → PackedRoundAt c base (frames+r.val*(4*q+2)) q (initialProjectionFrame (row r))
  jobAt : ∀ k< jobCount,∀ j<4*q+2,readBit c.mem base (jobs+k*(4*q+2)+j)=false

end ExactPatternStream.HashProof
end

/- Stage.ProjectionSeedInvariant -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

def SeedCells (w base jobs frames d q : ℕ) := jobKernelCells w base jobs d q ∪ jobKernelCells w base frames d q

def OutsideSeedBanks (d q frames jobs b : ℕ) : Prop :=
  (b< jobs ∨ jobs+(d+1)*(4*q+2)≤ b) ∧ (b< frames ∨ frames+d*(4*q+2)≤ b)

structure SeedRun {w : ℕ} (P : Program) (ω : ℕ→BitVec w) (base frames jobs d q : ℕ) (c e : Config w) : Prop where
  reaches : ∃ t,run P ω c t=e
  input : e.input=c.input
  output : e.output=c.output
  coin : e.coinPos=c.coinPos
  charge : e.written⊆c.written∪SeedCells w base jobs frames d q
  outside : ∀ j,OutsideSeedBanks d q frames jobs j → readBit e.mem base j=readBit c.mem base j

end ExactPatternStream.HashProof
end

/- Stage.ProjectionSeedLoop -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

structure SeedLimits (w d q base seeds frames jobs p : ℕ) : Prop where
  hw : 3≤ w
  wide : 4*q+2≤ w
  safe : 38≤ base
  count : 2*(d+1)<2^w
  seedEnd : seeds+q*(2*d)<2^w
  frameEnd : frames+d*(4*q+2)<2^w
  jobEnd : jobs+d*(4*q+2)<2^w
  seedCap : base+(seeds+q*(2*d))/w+1<2^w
  frameCap : base+(frames+d*(4*q+2))/w+1<2^w
  jobCap : base+(jobs+d*(4*q+2))/w+1<2^w
  seedJob : BitRangesApart seeds (q*(2*d)) jobs ((d+1)*(4*q+2))
  seedFrame : BitRangesApart seeds (q*(2*d)) frames (d*(4*q+2))
  apart : ProjectionBanksApart d q frames jobs
  pPos : 0< p
  pWidth : p≤2^q

end ExactPatternStream.HashProof
end

/- Stage.ProjectionGroupStart -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof

def emptyParserOps : List Assignment := [⟨.sub,50,50,50⟩,⟨.sub,51,51,51⟩]

def projectionGroupStartCode (entry : ℕ) : Program :=
  projectionSeedInitCode entry (entry+106) ++ emptyParserOps.map Assignment.instr ++ pauseLabelCode

structure ProjectionGroupStartAt (P : Program) (entry : ℕ) : Prop where
  seed : ProjectionSeedInitAt P entry (entry+106)
  empty : ∀ j < 2,P[entry+106+j]?=emptyParserOps[j]?.map Assignment.instr
  pause : PauseLabelAt P (entry+108)

end ExactPatternStream.HashProof

namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof

def groupStartCells (w base jobs frames d q : ℕ) : Finset ℕ :=
  SeedCells w base jobs frames d q ∪ regCells emptyParserOps ∪ pauseLabelCells base (frames+d*(4*q+2)) w

end ExactPatternStream.HashProof
end

/- Stage.ProjectionGroupFirst -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof CounterProof PackedRAM

def projectionGroupFirstCode (entry : ℕ) : Program :=
  [.bor 56 37 37] ++ projectionGroupStartCode (entry+1) ++ [.bor 37 56 56]

structure ProjectionGroupFirstAt (P : Program) (entry : ℕ) : Prop where
  save : P[entry]?=some (.bor 56 37 37)
  start : ProjectionGroupStartAt P (entry+1)
  restore : P[entry+150]?=some (.bor 37 56 56)

end ExactPatternStream.HashProof
end

/- Stage.FirstLearnedGroupFromRecord -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof

def learnedRecordGroupCode (entry : ℕ) : Program :=
  projectionGroupFirstCode entry ++ learnedGroupCode (entry+151)

structure LearnedRecordGroupAt (P : Program) (entry : ℕ) : Prop where
  openSeed : ProjectionGroupFirstAt P entry
  hash : LearnedGroupAt P (entry+151)

end ExactPatternStream.HashProof
end

/- Stage.ProjectionCountedGroup -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof

def countedGroupCells (w b base jobs frames d : ℕ) : Finset ℕ :=
  Finset.range 60 ∪ SeedCells w base jobs frames d (hashQ b)

end ExactPatternStream.HashProof
end

/- Stage.ProjectionGroupHeader -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof CounterProof PackedRAM

def groupHeaderOps : List Assignment :=
  [⟨.one,53,0,0⟩,⟨.add,54,53,53⟩,⟨.add,55,54,54⟩,⟨.add,55,55,53⟩,
   ⟨.add,55,55,55⟩,⟨.add,55,55,55⟩,⟨.add,55,55,53⟩,
   ⟨.add,55,55,55⟩,⟨.add,55,55,55⟩,⟨.add,55,55,53⟩,
   ⟨.add,55,55,55⟩,⟨.add,55,55,55⟩,
   ⟨.div,45,34,55⟩,⟨.or,46,36,36⟩,⟨.add,58,12,54⟩]

end ExactPatternStream.HashProof
end

/- Stage.ProjectionSeedScanArgs -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM ImplementationProof

def scanSeedArgs : List Assignment :=
  [⟨.or,24,1,1⟩,⟨.or,21,2,2⟩,⟨.or,22,3,3⟩,⟨.one,13,0,0⟩,⟨.add,14,13,13⟩,
   ⟨.add,9,10,10⟩,⟨.add,9,9,10⟩,⟨.add,9,9,35⟩,⟨.mul,9,34,9⟩,⟨.shr,9,9,13⟩,⟨.add,31,24,9⟩,
   ⟨.add,0,12,14⟩,⟨.mul,0,0,36⟩,⟨.or,2,45,45⟩,⟨.or,46,36,36⟩,⟨.or,56,37,37⟩,⟨.or,57,36,36⟩,
   ⟨.sub,50,13,13⟩,⟨.sub,51,13,13⟩]

structure ScannedHashArgs {w : ℕ} (a : Config w) (σ m i c base start bits : ℕ) : Prop where
  pointer : a.mem 1=BitVec.ofNat w start
  word : (a.mem 2).toNat=w
  heap : (a.mem 3).toNat=base
  depth : a.mem 10=BitVec.ofNat w (Nat.clog 2 (c+2))
  count : a.mem 12=BitVec.ofNat w c
  scale : a.mem 34=BitVec.ofNat w (340*hashB σ m)
  root : a.mem 35=BitVec.ofNat w (if i=0 then bigL σ m else 0)
  labelSize : (a.mem 36).toNat=bits
  hashSize : (a.mem 45).toNat=hashB σ m
  hashPrimeAt : (a.mem 32).toNat=hashPrime (hashB σ m)

structure PreparedHashArgs {w : ℕ} (a : Config w) (b base seeds cap bits : ℕ) (label : BitVec w) : Prop where
  word : (a.mem 21).toNat=w
  heap : (a.mem 22).toNat=base
  seed : (a.mem 24).toNat=seeds
  frames : (a.mem 31).toNat=seeds+cap
  modulus : (a.mem 32).toNat=hashPrime b
  hashSize : (a.mem 45).toNat=b
  labelSize : (a.mem 46).toNat=bits
  countZero : (a.mem 50).toNat=0
  valueZero : (a.mem 51).toNat=0
  labelAt : a.mem 56=label
  left : (a.mem 57).toNat=bits

end ExactPatternStream.HashProof
end

/- Stage.ProjectionGroupFromScan -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM ImplementationProof

def scannedGroupCode : Program :=
  groupHeaderOps.map Assignment.instr ++ scanSeedArgs.map Assignment.instr

end ExactPatternStream.HashProof
end

/- Stage.ProjectionScannedBanks -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

def scannedBankOps : List Assignment :=
  [⟨.one,13,0,0⟩,⟨.add,14,13,13⟩,⟨.div,12,45,14⟩,⟨.add,11,12,12⟩,
   ⟨.add,11,11,11⟩,⟨.add,23,11,14⟩,⟨.or,17,6,6⟩,⟨.mul,15,17,23⟩,
   ⟨.add,30,31,15⟩,⟨.add,30,30,11⟩]

end ExactPatternStream.HashProof
end

/- Stage.HashRoundCountRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks HashProof

def hashRoundCountCode : Program :=
  [.one 1, .add 3 1 1, .add 5 3 1, .sub 6 1 1,
   .sub 4 2 0, .bltz 4 7, .jmp 21,
   .sub 4 5 2, .bltz 4 10, .jmp 21,
   .udiv 2 2 3, .sub 2 2 1, .add 0 0 2, .sub 0 0 1, .udiv 0 0 2,
   .sub 4 0 5, .bltz 4 21, .udiv 3 0 5, .sub 0 0 3, .add 6 6 1, .jmp 15, .halt]

end ExactPatternStream.MachineProof
end

/- Stage.TriggerWeight -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof ResidualProof

def forestWeight (S : List ParseTree) := wt (leavesOf S)

end ExactPatternStream.SoundProof
end

/- Stage.OccurrenceInduction -/
section
namespace ExactPatternStream.CompletenessProof
open ExactPatternStream
open ResidualProof

def lemma92OccurrenceInduction_First (P T : List ℕ) (L : Level) : Prop :=
  L.P=(.base Leaf.guard false :: P.map (fun a => ParseTree.base (.sym a) true)) ∧
  L.T=T.map (fun a => ParseTree.base (.sym a) true) ∧
  L.AT=List.replicate (T.length+1) true ∧ L.stackP=[] ∧ L.stackT=[] ∧ L.w=1

end ExactPatternStream.CompletenessProof
end

/- Stage.WeightInvariant -/
section
namespace ExactPatternStream.WeightProof
open ExactPatternStream

def Accurate (σ m d : ℕ) (t : ParseTree) : Prop :=
  let z := cntOf σ m t.label
  IsCounter (kCnt σ m) z ∧ (val z:ℝ)≤ wt t.leaves ∧
    (wt t.leaves:ℝ)≤ Real.exp ((d:ℝ)*(2:ℝ)⁻¹^kCnt σ m)*(val z:ℝ)

end ExactPatternStream.WeightProof
end

/- Stage.CandidateWeight -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof

def remaining (L : Level) := wt (leavesOf (L.P.drop 1) ++ L.Res)

end ExactPatternStream.SoundProof
end

/- Stage.MassBalance -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof ResidualProof

def consumed (B : List Level) (j : ℕ) := ∑ i ∈ Finset.range j, wt (lvl B i).V'

end ExactPatternStream.SoundProof
end

/- Stage.ReverseGeometry -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof

def pforest (L : Level) := paddedNodes L.P L.AP L.i L.w L.u L.c L.v
def tforest (L : Level) := paddedNodes L.T L.AT L.i L.w L.u L.c L.v
def pcut (L : Level) := (pforest L).length/L.g*L.g
def rightPart (L : Level) := slice (pforest L) (pcut L) (pforest L).length

structure ParentFacts (L D : Level) : Prop where
  plen : D.P.length=(pforest L).length/L.g
  tlen : D.T.length=(tforest L).length/L.g
  width : D.w=L.w*L.g
  remainder : D.Res=leavesOf (rightPart L)++L.Res
  text : D.Tbar=leavesOf (tforest L)++leavesOf L.stackT
  bits : D.AT=groupedBits (paddedBits L.T L.AT L.i L.u L.c L.v) ((tforest L).length/L.g) L.g

end ExactPatternStream.SoundProof
end

/- Stage.FirstAndErasure -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof ResidualProof

def priorTriggers (B : List Level) (j : ℕ) := (List.range j).flatMap (fun k => (lvl B k).V')

structure History (B : List Level) (j : ℕ) (guard Praw Traw : List Leaf) : Prop where
  head : (lvl B j).P.head?.map ParseTree.leaves=some (guard++priorTriggers B j)
  p : erase (lvl B j).Pbar .hash=Praw
  t : erase (lvl B j).Tbar .hash=Traw
  act : (lvl B j).AP.getD 1 false=true

end ExactPatternStream.SoundProof
end

/- Stage.ProjectionInternalCalls -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM SoundProof

structure InternalLabelDelivery {w : Nat} (P : Program) (ω : Nat→BitVec w) (c : Config w)
    (ticks pc σ m i d b base jobs frames : Nat) (x : Label) (R : Finset Nat) : Prop where
  site : (run P ω c ticks).pc=pc
  label : (run P ω c ticks).mem 37=packedLabelWord w σ m i x
  codedWidth : ((run P ω c ticks).mem 46).toNat=levelBits σ m i
  hashWidth : ((run P ω c ticks).mem 45).toNat=b
  registers : JobLoopRegs (run P ω c ticks) d (hashQ b) base jobs frames (hashPrime b)
  image : ∀ j,frames ≤ j → j < jobs+(d+1)*(4*hashQ b+2) →
    readBit (run P ω c ticks).mem base j=readBit c.mem base j
  writes : (run P ω c ticks).written⊆R

end ExactPatternStream.HashProof
end

/- Stage.ProjectionScannedCallback -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof ImplementationProof

def scannedCallbackCode (entry : ℕ) : Program :=
  scannedGroupCode ++ (hashRoundCountCode.take 21).map (offsetInstr (entry+34)) ++
    scannedBankOps.map Assignment.instr ++ [.bor 37 56 56]

structure ScannedCallbackAt (P : Program) (entry : ℕ) : Prop where
  prep : ∀ j < 34,P[entry+j]?=scannedGroupCode[j]?
  rounds : AtBoundary P hashRoundCountCode (entry+34) 21
  banks : ∀ j < 10,P[entry+55+j]?=scannedBankOps[j]?.map Assignment.instr
  restore : P[entry+65]?=some (.bor 37 56 56)

end ExactPatternStream.HashProof
end

/- Stage.FirstLearnedScanned -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof ImplementationProof

def scannedReplayArgs : List Assignment :=
  [⟨.or,40,42,42⟩,⟨.one,58,0,0⟩,⟨.add,58,43,58⟩]

def scannedLearnedCode (entry : ℕ) : Program :=
  scannedCallbackCode entry ++ scannedReplayArgs.map Assignment.instr ++ learnedRecordGroupCode (entry+69)

structure ScannedLearnedAt (P : Program) (entry : ℕ) : Prop where
  scan : ScannedCallbackAt P entry
  args : ∀ j<3,P[entry+66+j]?=scannedReplayArgs[j]?.map Assignment.instr
  replay : LearnedRecordGroupAt P (entry+69)

end ExactPatternStream.HashProof
end

/- Stage.FirstParentCounter -/
section
namespace ExactPatternStream.CounterProof

abbrev parentMerge (k : ℕ) (a b : ℕ×ℕ) := roundK k (val a+val b)

def counterRunRow (c z : ℕ) (a b d : ℕ×ℕ) : List (ℕ×ℕ) :=
  a :: (List.replicate c b ++ d :: List.replicate z (0,0))

def evalParentCounter (k : ℕ) : ℕ → ℕ → (ℕ×ℕ) → (ℕ×ℕ) → (ℕ×ℕ) → ℕ×ℕ
  | 0,_,a,_,d => parentMerge k a d
  | t+1,c,a,b,d => evalParentCounter k t ((c-1)/2) (parentMerge k a b) (parentMerge k b b)
      (if c%2=0 then parentMerge k b d else parentMerge k d (0,0))

end ExactPatternStream.CounterProof
end

/- Stage.FirstCounterMergeValue -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof

def firstCounterScratch : Finset ℕ := (Finset.range 11 ∪ Finset.Icc 80 84) ∪ {37}

structure ParentSegment {w : ℕ} (Q : Program) (ω : ℕ→BitVec w) (c d : Config w) : Prop where
  reach : Reach Q ω c d
  input : d.input=c.input
  output : d.output=c.output
  coins : d.coinPos=c.coinPos
  frame : ∀ i,i∉firstCounterScratch → d.mem i=c.mem i
  writes : d.written⊆c.written∪firstCounterScratch

def parentMergePrep (x y : ℕ) : List Assignment :=
  [⟨.or,1,x,x⟩,⟨.or,3,y,y⟩,⟨.sub,2,1,1⟩,⟨.sub,4,1,1⟩]

def parentValueCode (e x y dst : ℕ) : Program :=
  (parentMergePrep x y).map Assignment.instr ++ mergeCounterCode.map (offsetInstr (e+4)) ++ [.shl dst 8 9]

structure ParentValueAt (Q : Program) (e x y dst : ℕ) : Prop where
  load : ∀ i<4,Q[e+i]?=(parentMergePrep x y)[i]?.map Assignment.instr
  merge : AtBoundary Q mergeCounterCode (e+4) 12
  save : Q[e+16]?=some (.shl dst 8 9)

end ExactPatternStream.ImplementationProof
end

/- Stage.FirstCounterLoopControl -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof

def parentTestOps : List Assignment := [⟨.one,6,0,0⟩,⟨.sub,7,80,6⟩]

def parentSelectOps : List Assignment :=
  [⟨.add,10,6,6⟩,⟨.mod,84,80,10⟩,⟨.sub,84,6,84⟩,⟨.mul,84,84,82⟩,
   ⟨.sub,80,80,6⟩,⟨.shr,80,80,6⟩]

def parentLoopCode (e : ℕ) : Program :=
  parentTestOps.map Assignment.instr ++ [.bltz 7 (e+61)] ++ parentSelectOps.map Assignment.instr ++
  parentValueCode (e+9) 83 84 83 ++ parentValueCode (e+26) 81 82 81 ++
  parentValueCode (e+43) 82 82 82 ++ [.jmp e] ++ parentValueCode (e+61) 81 83 81

structure ParentLoopAt (Q : Program) (e : ℕ) : Prop where
  test : ∀ i<2,Q[e+i]?=parentTestOps[i]?.map Assignment.instr
  branch : Q[e+2]?=some (.bltz 7 (e+61))
  select : ∀ i<6,Q[e+3+i]?=parentSelectOps[i]?.map Assignment.instr
  right : ParentValueAt Q (e+9) 83 84 83
  left : ParentValueAt Q (e+26) 81 82 81
  middle : ParentValueAt Q (e+43) 82 82 82
  back : Q[e+60]?=some (.jmp e)
  last : ParentValueAt Q (e+61) 81 83 81

end ExactPatternStream.ImplementationProof
end

/- Stage.FirstCounterLoop -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof

structure ParentRow {w : ℕ} (z : Config w) (k count : ℕ) (a b d : ℕ×ℕ) : Prop where
  precision : (z.mem 5).toNat=k
  size : (z.mem 80).toNat=count
  left : (z.mem 81).toNat=val a
  middle : (z.mem 82).toNat=val b
  right : (z.mem 83).toNat=val d

end ExactPatternStream.ImplementationProof
end

/- Stage.FirstCounterRun -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof

def parentStartOps : List Assignment :=
  [⟨.one,6,0,0⟩,⟨.add,7,6,6⟩,⟨.add,10,7,7⟩,⟨.shr,5,141,10⟩,⟨.add,5,5,7⟩,
   ⟨.or,80,258,258⟩,⟨.sub,81,6,6⟩,⟨.one,82,0,0⟩,⟨.one,83,0,0⟩]

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainedCounterFields -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof

def trainedCounterFieldOps : List Assignment :=
  [⟨.or,81,6,6⟩,⟨.or,82,1,1⟩,⟨.or,83,0,0⟩,⟨.or,80,2,2⟩,
   ⟨.one,6,0,0⟩,⟨.add,7,6,6⟩,⟨.add,10,7,7⟩,⟨.shr,5,141,10⟩,
   ⟨.add,0,7,6⟩,⟨.shl,0,75,0⟩,⟨.shl,10,6,5⟩,⟨.div,0,0,10⟩,
   ⟨.add,10,5,0⟩,⟨.add,5,5,7⟩,⟨.add,7,5,6⟩,⟨.shl,84,6,7⟩,⟨.shl,3,6,10⟩]

structure PackedCounterFields {w : ℕ} (σ m : ℕ) (d : Config w) : Prop where
  one : d.mem 6=1
  precision : (d.mem 5).toNat=kCnt σ m
  exponent : (d.mem 10).toNat=expBits σ m
  expRadix : (d.mem 3).toNat=2^expBits σ m
  mantRadix : (d.mem 84).toNat=2^(kCnt σ m+1)

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainedCounterDecode -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof

def trainedValueOps (dst : ℕ) : List Assignment :=
  [⟨.shr,0,dst,6⟩,⟨.mod,7,0,3⟩,⟨.shr,0,0,10⟩,⟨.mod,0,0,84⟩,⟨.shl,dst,0,7⟩]

end ExactPatternStream.ImplementationProof
end

/- Stage.OnlineReportPattern -/
section
namespace ExactPatternStream.OnlineReport
open CompletenessProof ImplementationProof

inductive Probe where
  | first
  | symbol (head : Label)
  | counting (head u : Label) (c : ℕ)
  | fixed (head u : Label) (c : ℕ) (v : Label)
  deriving DecidableEq

def probeRead : Probe → Label → Probe
  | .first, a => .symbol a
  | .symbol head, a => .counting head a 1
  | .counting head u c, a =>
      if a=u then .counting head u (c+1) else .fixed head u c a
  | q@(.fixed ..), _ => q

end ExactPatternStream.OnlineReport
end

/- Stage.OnlineReportResidualTraining -/
section
namespace ExactPatternStream.OnlineReport
open CompletenessProof SoundProof

def completionsOf (nodes : List ParseTree) : List (Option LeafItem) :=
  nodes.flatMap (fun t => (nodeItems t).map some ++ [none])

def promotionPhase (L : Level) := completionsOf ((L.P.take L.g).drop 1) ++ [none]

def trainingPrefix (B : List Level) : ℕ → List (Option LeafItem)
  | 0 => []
  | j+1 => trainingPrefix B j ++ promotionPhase (lvl B j)

def finishPhase (L : Level) := completionsOf (L.P.drop 1) ++ (L.stackP.flatMap nodeItems).map some

end ExactPatternStream.OnlineReport
end

/- Stage.OnlineReportTraining -/
section
namespace ExactPatternStream.OnlineReport
open ImplementationProof CompletenessProof ResidualProof SoundProof

def Discovered (L : Level) : Prop :=
  let s:=labels L.P; let g:=s.getD 0 default
  0< L.c ∧ s.take L.g=([g]++List.replicate L.c L.u)++[L.v] ∧
    (s.take L.g).foldl probeRead .first=.fixed g L.u L.c L.v ∧
    s.foldl probeRead .first=.fixed g L.u L.c L.v ∧
    (s.take L.g).foldl (triggerRead L.u L.c) (triggerStart L.c false)=(0,alphaOf L.v)

def spelled (events : List (Option LeafItem)) :=
  (events.filterMap id).flatMap LeafItem.expand

end ExactPatternStream.OnlineReport
end

/- Stage.OnlineReportLearn -/
section
namespace ExactPatternStream.OnlineReport
open ImplementationProof CompletenessProof ResidualProof SoundProof

def Probe.locked : Probe → Bool
  | .fixed .. => true
  | _ => false

def discoverEvents {Item : Type*} (state : Probe) :
    List (LevelEvent Item Label) → Probe × Option (List (LevelEvent Item Label))
  | [] => (state,none)
  | .leaf _ :: rest => discoverEvents state rest
  | .done label :: rest =>
    let next:=probeRead state label
    if next.locked then (next,some rest) else discoverEvents next rest

end ExactPatternStream.OnlineReport
end

/- Stage.OnlineReportDigest -/
section
namespace ExactPatternStream.OnlineReport
open ImplementationProof

def discoverDigest {p : ℕ} (a : ZMod p) (q : Probe) (d : ℕ×ZMod p) :
    List (LevelEvent LeafItem Label) → (Probe × (ℕ×ZMod p)) × Option (List (LevelEvent LeafItem Label))
  | [] => ((q,d),none)
  | .leaf x :: es => discoverDigest a q (patternStep a d (some x)) es
  | .done x :: es =>
    let next:=probeRead q x
    if next.locked then ((next,(0,0)),some es) else discoverDigest a next (0,0) es

end ExactPatternStream.OnlineReport
end

/- Stage.OnlinePad -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream

variable {α : Type*}

def padResidue (c : ℕ) (z : ℤ) : Fin (c+2) :=
  ⟨(z % ((c:ℤ)+2)).toNat, by
    have h := Int.emod_lt_of_pos z (show 0 < (c:ℤ)+2 by omega)
    omega⟩

def padEmit (c : ℕ) (marker a : α) (hit : Bool) (q : Fin (c+2)) :
    (List α × List Bool) × Fin (c+2) :=
  if hit then
    ((a :: List.replicate q.val marker, List.replicate q.val false ++ [true]), padResidue c (-1))
  else (([a], [false]), padResidue c ((q.val:ℤ)-1))

def lemma92OnlinePad_cat (p r : List α × List Bool) : List α × List Bool := (p.1++r.1, p.2++r.2)

def padSignals (c : ℕ) (marker : α) (hit : ℕ → Bool) :
    ℕ → Fin (c+2) → List α → List α × List Bool
  | _, _, [] => ([], [])
  | i, q, a::xs =>
    let out := padEmit c marker a (hit i) q
    lemma92OnlinePad_cat out.1 (padSignals c marker hit (i+1) out.2 xs)

end ExactPatternStream.ImplementationProof
end

/- Stage.OnlinePadReader -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream

def readPadded (u v marker : Label) (c : ℕ) :
    TriggerState c → Fin (c+2) → List Label → List Label × List Bool
  | _, _, [] => ([], [])
  | q, r, a::xs =>
    let out := padEmit c marker a (triggerHit u v c q a) r
    let tail := readPadded u v marker c (triggerRead u c q a) out.2 xs
    (out.1.1 ++ tail.1, out.1.2 ++ tail.2)

def padNext (u v : Label) (c : ℕ) (s : TriggerState c × Fin (c+2)) (a : Label) :
    TriggerState c × Fin (c+2) :=
  (triggerRead u c s.1 a, if triggerHit u v c s.1 a then padResidue c (-1)
    else padResidue c ((s.2.val:ℤ)-1))

def lemma92OnlinePadReader_fullHits (S : List Label) (A : List Bool) (u v : Label) (c j : ℕ) :=
  decide ((trigOcc S A u c v).any (fun x => decide (x+c=j)) = true)

end ExactPatternStream.ImplementationProof
end

/- Stage.OnlineForward -/
section
namespace ExactPatternStream.ImplementationProof

variable {L : Type*}

def markerEvents (item : L) (marker : Label) : ℕ → List (LevelEvent L (Label×Bool))
  | 0 => []
  | n+1 => .leaf item :: .done (marker,decide (n=0)) :: markerEvents item marker n

def padPacket (item : L) (marker a : Label) (hit : Bool) (n : ℕ) :
    List (LevelEvent L (Label×Bool)) :=
  if hit then .done (a,decide (n=0)) :: markerEvents item marker n
  else [.done (a,false)]

def padForward (u v marker : Label) (c : ℕ) (item : L) :
    TriggerState c → Fin (c+2) → List (LevelEvent L Label) → List (LevelEvent L (Label×Bool))
  | _, _, [] => []
  | q, r, .leaf x::es => .leaf x :: padForward u v marker c item q r es
  | q, r, .done a::es =>
    let hit := triggerHit u v c q a
    padPacket item marker a hit r.val ++
      padForward u v marker c item (triggerRead u c q a) (padEmit c marker a hit r).2 es

end ExactPatternStream.ImplementationProof
end

/- Stage.OnlinePadTrace -/
section
namespace ExactPatternStream.ImplementationProof

variable {L α : Type*}

def markerNodes (item : L) (marker : Label) : ℕ → List (TraceNode L (Label×Bool))
  | 0 => []
  | n+1 => ([item],marker,decide (n=0))::markerNodes item marker n

def packetNodes (item : L) (marker : Label) (n : TraceNode L Label) (hit : Bool) (k : ℕ) :
    List (TraceNode L (Label×Bool)) :=
  if hit then (n.1,n.2,decide (k=0))::markerNodes item marker k else [(n.1,n.2,false)]

def paddedTraceNodes (u v marker : Label) (c : ℕ) (item : L) :
    TriggerState c → Fin (c+2) → List (TraceNode L Label) → List (TraceNode L (Label×Bool))
  | _, _, [] => []
  | q, r, n::ns =>
    let h:=triggerHit u v c q n.2
    packetNodes item marker n h r.val ++
      paddedTraceNodes u v marker c item (triggerRead u c q n.2) (padEmit c marker n.2 h r).2 ns

end ExactPatternStream.ImplementationProof
end

/- Stage.OnlinePatternTerminal -/
section
namespace ExactPatternStream.OnlineReport
open ImplementationProof

def patternTail (L : Level) : List (LevelEvent LeafItem Label) :=
  levelTrace ((L.P.drop 1).map (fun t=>(nodeItems t,t.label))) (L.stackP.flatMap nodeItems)

def patternHead (L : Level) : Label := (labels L.P).getD 0 default

end ExactPatternStream.OnlineReport
end

/- Stage.TrainedHeadCounter -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport

def firstPromotionGroup (L : Level) : List Label := patternHead L :: (List.replicate L.c L.u++[L.v])

end ExactPatternStream.ImplementationProof
end

/- Stage.PackedBudgetReachable -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream SoundProof CompletenessProof ResidualProof WeightProof

def payloadCounterInputs (σ m : ℕ) (L : Level) (S : List ParseTree) (A : List Bool) (q : ℕ) :=
  let Z := payload S A L.i L.w L.u L.c L.v
  let g := L.c+2
  (slice Z (q*g) ((q+1)*g)).map fun a => cntOf σ m a.2.label

end ExactPatternStream.ImplementationProof
end

/- Stage.SeedLookupOperands -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof

def lookupOperands : List Assignment :=
  [⟨.div,12,5,9⟩,⟨.add,7,7,12⟩,⟨.mod,13,5,9⟩,⟨.sub,13,9,13⟩,
   ⟨.sub,13,13,2⟩,⟨.sub,14,6,5⟩,⟨.div,15,13,14⟩,⟨.add,15,15,2⟩,
   ⟨.div,15,2,15⟩,⟨.sub,17,2,15⟩,⟨.sub,14,14,2⟩,⟨.mul,5,13,15⟩,
   ⟨.mul,17,14,17⟩,⟨.add,5,5,17⟩]

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedRowDecode -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow

def appendDigit (R : ℕ) (v d : ℕ) := v*R+d

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedRowAccess -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof

def getCode : Program :=
  [.load 3 7,.sub 17 5 2,.bltz 17 6,.udiv 3 3 16,.sub 5 5 2,.jmp 1,
   .umod 3 3 16,.udiv 4 3 1,.umod 3 3 1,.halt]

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedIndexedLookup -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof

def indexedLookupCode (entry : ℕ) : Program :=
  lookupOperands.map Assignment.instr ++ (getCode.take 9).map (offsetInstr (entry+14))

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedRecordPairStore -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof HashProof PackedRAM CounterProof

def recordPairOperands : List Assignment :=
  [⟨.shl,15,4,23⟩,⟨.or,15,15,3⟩,⟨.or,1,22,22⟩,⟨.or,2,20,20⟩,
   ⟨.or,3,21,21⟩,⟨.add,4,23,23⟩]

def recordPairCode : Program := recordPairOperands.map Assignment.instr++putFieldCode

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedCopyLoopControl -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof PackedRAM HashProof CounterProof

structure CopyRegs {w : ℕ} (m : ℕ → BitVec w) (i left p total addr g base off q first : ℕ) : Prop where
  index : (m 60).toNat=i
  remaining : (m 61).toNat=left
  prime : (m 62).toNat=p
  totalSize : (m 63).toNat=total
  source : (m 64).toNat=addr
  factor : (m 65).toNat=g
  width : (m 66).toNat=w
  record : (m 67).toNat=base
  offset : (m 68).toNat=off
  bits : (m 69).toNat=q
  initialIndex : (m 70).toNat=first

def copyArgOps : List Assignment :=
  [⟨.one,2,0,0⟩,⟨.or,1,62,62⟩,⟨.mul,16,62,62⟩,⟨.add,5,70,60⟩,
   ⟨.or,6,63,63⟩,⟨.or,7,64,64⟩,⟨.or,9,65,65⟩,⟨.or,20,66,66⟩,
   ⟨.or,21,67,67⟩,⟨.add,22,60,60⟩,⟨.mul,22,69,22⟩,⟨.add,22,68,22⟩,⟨.or,23,69,69⟩]

structure CopyArgs {w : ℕ} (m : ℕ → BitVec w) (i p total addr g base off q first : ℕ) : Prop where
  unit : m 2=1
  prime : (m 1).toNat=p
  radix : (m 16).toNat=p*p
  index : (m 5).toNat=first+i
  totalSize : (m 6).toNat=total
  source : (m 7).toNat=addr
  factor : (m 9).toNat=g
  width : (m 20).toNat=w
  record : (m 21).toNat=base
  destination : (m 22).toNat=off+q*(2*i)
  bits : (m 23).toNat=q

def copyNextOps : List Assignment := [⟨.one,2,0,0⟩,⟨.add,60,60,2⟩,⟨.sub,61,61,2⟩]

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedFirstCopyArgs -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof PackedRAM HashProof CounterProof

def firstCopyCursorOps : List Assignment :=
  [⟨.sub,60,60,60⟩,⟨.sub,70,70,70⟩,⟨.or,62,192,192⟩,⟨.or,65,194,194⟩,
   ⟨.one,63,0,0⟩,⟨.add,63,63,63⟩,⟨.div,69,45,63⟩,⟨.sub,61,202,64⟩,
   ⟨.mul,61,65,61⟩,⟨.sub,63,65,203⟩,⟨.add,61,61,63⟩,⟨.or,63,61,61⟩]

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedFirstRecordAddresses -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof PackedRAM HashProof CounterProof

def firstRecordAddressOps : List Assignment :=
  [⟨.one,60,0,0⟩,⟨.add,61,60,60⟩,⟨.add,67,61,61⟩,⟨.add,64,67,67⟩,
   ⟨.add,64,64,60⟩,⟨.shl,64,60,64⟩,⟨.add,67,67,60⟩,⟨.shl,67,60,67⟩,
   ⟨.add,67,67,64⟩,⟨.mul,67,67,75⟩,⟨.div,67,67,194⟩,⟨.add,67,67,64⟩,
   ⟨.add,67,67,60⟩,⟨.or,66,1,1⟩,⟨.add,68,76,76⟩,⟨.add,68,68,60⟩]

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.ProbeCircuit -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks OnlineReport

def probeOps : List Assignment :=
  eqOps 9 0 1 ++
  [⟨.sub,10,8,9⟩,⟨.mul,10,3,10⟩,
   ⟨.sub,11,8,3⟩,⟨.sub,12,0,1⟩,⟨.mul,12,11,12⟩,⟨.add,1,1,12⟩,
   ⟨.add,2,2,9⟩,⟨.sub,2,2,8⟩,⟨.mul,2,3,2⟩,⟨.add,2,8,2⟩,⟨.one,3,0,0⟩]

end ExactPatternStream.MachineProof
end

/- Stage.OnlineGroupBits -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream.CompletenessProof

variable {α δ β : Type*}

def groupBitStep (step : δ → α → δ) (d : δ×Bool) (a : α×Bool) : δ×Bool :=
  (step d.1 a.1,a.2)

end ExactPatternStream.ImplementationProof
end

/- Stage.OnlineLevel -/
section
namespace ExactPatternStream.ImplementationProof

variable {L δ β : Type*}

def runLevel (u v marker : Label) (c : ℕ) (item : L) (first : Bool)
    (init : δ) (step : δ → Label → δ) (finish : δ → β) (es : List (LevelEvent L Label)) :=
  let ps := padForward u v marker c item (triggerStart c first) (padResidue c (-1)) es
  groupFeed c (init,false) (groupBitStep step) (fun d => (finish d.1,d.2)) (c+1) (init,false) ps

end ExactPatternStream.ImplementationProof
end

/- Stage.FusedLevel -/
section
namespace ExactPatternStream.ImplementationProof
variable {I D B : Type}

structure FusedPacket (D B : Type) where
  padding : ℕ
  complete : Option (B×Bool)
  remaining : ℕ
  state : D×Bool

def FusedPacket.events (p : FusedPacket D B) (item : I) : List (LevelEvent I (B×Bool)) :=
  List.replicate p.padding (.leaf item)++p.complete.toList.map LevelEvent.done

def addMarkers (step : D→Label→D) (marker : Label) : ℕ→D→D
  | 0,d => d
  | n+1,d => addMarkers step marker n (step d marker)

def fusedPacket (c : ℕ) (init : D) (step : D→Label→D) (finish : D→B)
    (marker a : Label) (hit : Bool) (r : ℕ) (d : D) : FusedPacket D B :=
  let v:=step d a
  if hit then ⟨r,some (finish (addMarkers step marker r v),true),c+1,(init,false)⟩
  else match r with
    | 0 => ⟨0,some (finish v,false),c+1,(init,false)⟩
    | n+1 => ⟨0,none,n,(v,false)⟩

def fusedRead (u v marker : Label) (c : ℕ) (item : I) (init : D)
    (step : D→Label→D) (finish : D→B) :
    TriggerState c→ℕ→D×Bool→List (LevelEvent I Label)→List (LevelEvent I (B×Bool))
  | _,_,_,[] => []
  | q,r,d,.leaf x::xs => .leaf x :: fusedRead u v marker c item init step finish q r d xs
  | q,r,d,.done a::xs =>
    let p:=fusedPacket c init step finish marker a (triggerHit u v c q a) r d.1
    p.events item++fusedRead u v marker c item init step finish (triggerRead u c q a) p.remaining p.state xs

end ExactPatternStream.ImplementationProof
end

/- Stage.EventDispatch -/
section
namespace ExactPatternStream.Dispatch

structure Handler (S A B : Type) where
  push : {R : Type} → (R → B → R) → S → R → A → S × R

def Handler.feed {S A B R : Type} (h : Handler S A B) (sink : R → B → R)
    (s : S) (r : R) (xs : List A) : S × R :=
  xs.foldl (fun q x => h.push sink q.1 q.2 x) (s,r)

def Models {S A B : Type} (h : Handler S A B) (step : S → A → S × List B) : Prop :=
  ∀ (R : Type) (sink : R → B → R) (s : S) (r : R) (x : A),
    h.push sink s r x=((step s x).1,(step s x).2.foldl sink r)

def events {S A B : Type} (step : S → A → S × List B) : S → List A → S × List B
  | s,[] => (s,[])
  | s,x::xs =>
    let head := step s x
    let tail := events step head.1 xs
    (tail.1,head.2++tail.2)

def Handler.thenDo {S T A B C : Type} (h : Handler S A B) (k : Handler T B C) :
    Handler (S×T) A C where
  push sink st acc x :=
    let out := h.push (fun q b => k.push sink q.1 q.2 b) st.1 (st.2,acc) x
    ((out.1,out.2.1),out.2.2)

end ExactPatternStream.Dispatch
end

/- Stage.FlatScheduler -/
section
namespace ExactPatternStream.ImplementationProof
open Dispatch

structure FlatStage (I S : Type) where
  item : I
  update : S → Label → S × ℕ × Option Label
  state : S

def repeatLeaves {I R : Type} (sink : R→LevelEvent I Label→R) (item : I) : ℕ→R→R
  | 0,acc => acc
  | n+1,acc => repeatLeaves sink item n (sink acc (.leaf item))

def singleFlat {I S : Type} (f : FlatStage I S) :
    LevelEvent I Label → FlatStage I S × List (LevelEvent I Label)
  | .leaf x => (f,[.leaf x])
  | .done a =>
    let z:=f.update f.state a
    ({f with state:=z.1}, List.replicate z.2.1 (.leaf f.item)++z.2.2.toList.map LevelEvent.done)

def sweep {I S R : Type} (sink : R→LevelEvent I Label→R) :
    List (FlatStage I S) → Option Label → R → List (FlatStage I S) × R
  | stages,none,acc => (stages,acc)
  | [],some a,acc => ([],sink acc (.done a))
  | f::fs,some a,acc =>
    let z:=f.update f.state a
    let next:=sweep sink fs z.2.2 (repeatLeaves sink f.item z.2.1 acc)
    ({f with state:=z.1}::next.1,next.2)

def sweepHandler {I S : Type} :
    Handler (List (FlatStage I S)) (LevelEvent I Label) (LevelEvent I Label) where
  push sink st acc e := match e with
    | .leaf x => (st,sink acc (.leaf x))
    | .done a => sweep sink st (some a) acc

def flatSequence {I S : Type} : List (FlatStage I S) → List (LevelEvent I Label) → List (LevelEvent I Label)
  | [],es => es
  | f::fs,es => flatSequence fs (events singleFlat f es).2

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainingPacket -/
section
namespace ExactPatternStream.ImplementationProof
open Dispatch OnlineReport

structure TopPacket (I : Type) where
  leaves : List I
  parent : Option Label

def TopPacket.trace {I : Type} (q : TopPacket I) : List (LevelEvent I Label) :=
  q.leaves.map LevelEvent.leaf++q.parent.toList.map LevelEvent.done

def packetSweep {I S : Type} : List (FlatStage I S)→Option Label→List (FlatStage I S)×TopPacket I
  | fs,none => (fs,⟨[],none⟩)
  | [],some a => ([],⟨[],some a⟩)
  | f::fs,some a =>
    let z:=f.update f.state a
    let up:=packetSweep fs z.2.2
    ({f with state:=z.1}::up.1,⟨List.replicate z.2.1 f.item++up.2.leaves,up.2.parent⟩)

def probePacket {p : ℕ} (a : ZMod p) (q : Probe) (digest : ℕ×ZMod p)
    (packet : TopPacket LeafItem) : Probe × (ℕ×ZMod p) × Bool :=
  match packet.parent with
  | none => (q,packet.leaves.foldl (fun d x=> patternStep a d (some x)) digest,false)
  | some x => let z:=probeRead q x; (z,(0,0),z.locked)

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainingSweep -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport Dispatch

abbrev ProbeAcc (p : ℕ) := Probe × (ℕ × ZMod p) × Bool

def trainSink {p : ℕ} (a : ZMod p) (r : ProbeAcc p) :
    LevelEvent LeafItem Label → ProbeAcc p
  | .leaf x => (r.1,patternStep a r.2.1 (some x),r.2.2)
  | .done x => let q:=probeRead r.1 x; (q,(0,0),q.locked)

def trainSweep {p : ℕ} {S : Type} (a : ZMod p) (fs : List (FlatStage LeafItem S))
    (q : Probe) (d : ℕ×ZMod p) (x : ℕ) :=
  sweep (trainSink a) fs (some (.raw x))
    (q,patternStep a d (some (.one (.sym x))),false)

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainingProbeRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks OnlineReport ImplementationProof

def trainingDoneOps : List Assignment :=
  probeOps ++ [⟨.xor, 4, 4, 4⟩, ⟨.xor, 5, 5, 5⟩]

def trainingDoneCode : Program :=
  trainingDoneOps.map Assignment.instr

end ExactPatternStream.MachineProof
end

/- Stage.TrainingProbeState -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks OnlineReport ImplementationProof

def trainingProbeRep {w : ℕ} (enc : Label → BitVec w) (c : Config w) : Probe → Prop
  | .first => False
  | .symbol h => c.mem 6 = enc h ∧ c.mem 3 = 0
  | .counting h u n =>
      c.mem 6 = enc h ∧ c.mem 3 = 1 ∧ c.mem 1 = enc u ∧ c.mem 2 = BitVec.ofNat w n
  | .fixed h u n v =>
      c.mem 6 = enc h ∧ c.mem 3 = 1 ∧ c.mem 1 = enc u ∧ c.mem 2 = BitVec.ofNat w n ∧ c.mem 0 = enc v

def trainingProbeComparison {w : ℕ} (enc : Label → BitVec w) (incoming : Label) : Probe → Prop
  | .counting _ u _ => enc incoming = enc u ↔ incoming = u
  | _ => True

end ExactPatternStream.MachineProof
end

/- Stage.TrainedProbeCounter -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport

def trainedProbeCounterCode (e : ℕ) : Program :=
  (trainedCounterFieldOps++trainedValueOps 81++trainedValueOps 82++trainedValueOps 83).map Assignment.instr
    ++ parentLoopCode (e+32)

end ExactPatternStream.ImplementationProof
end

/- Stage.FirstCounterPack -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof

def parentFieldOps : List Assignment :=
  [⟨.one,6,0,0⟩,⟨.add,7,6,6⟩,⟨.add,10,172,258⟩,⟨.add,10,10,7⟩,⟨.add,10,10,6⟩,
   ⟨.div,10,193,10⟩,⟨.add,0,5,6⟩,⟨.add,7,7,142⟩,⟨.add,7,7,141⟩,⟨.add,7,7,0⟩,⟨.sub,10,10,7⟩]

def parentPackOps : List Assignment :=
  [⟨.shl,37,41,0⟩,⟨.add,37,37,8⟩,⟨.shl,37,37,10⟩,⟨.add,37,37,9⟩,
   ⟨.add,37,37,37⟩,⟨.add,37,37,6⟩]

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainedParentPack -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport

def trainedPackCode : Program :=
  trainedCounterFieldOps.map Assignment.instr ++ [.add 0 5 6] ++ parentPackOps.map Assignment.instr

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainedFullParent -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport

def trainedFullParentCode (e : ℕ) : Program := trainedProbeCounterCode e++trainedPackCode

end ExactPatternStream.ImplementationProof
end

/- Stage.PromotionRootPayload -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof PackedRAM CounterProof HashProof

noncomputable def firstRecordPayload {w σ m L : ℕ} (n c : ℕ) (s : HSeed L (hashB σ m)) (u v : Label) : List Bool :=
  countedCallbackFields (h:=countHashBits σ m 0 c) counterRecordSeed
    ((Nat.clog 2 (c+2)+1)*slotBits (kCnt σ m) n+3)
    (learnedCallbackState (σ:=σ) (m:=m) (i:=0) (w:=w) s c u v)

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.PromotionPublicState -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SeedRow

def FirstPromotionStorage {σ w : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (c : Config w) : Prop :=
  let m := P.length
  let g := w / (2 * hashQ (hashB σ m))
  PromotionHeapImage P T seed 0 c (fun _ => []) ∧
    ∃ initial, PausedPromotionSource c g (promotionHeapBase w σ m)
      (promotionPackedState seed (seededBuild P T seed) 1 g initial) ∧ (c.mem 170).toNat=T.length

end ExactPatternStream.ImplementationProof
end

/- Stage.CountHeaderEncode -/
section
namespace ExactPatternStream.PackedRAM
open ImplementationProof

def reverseCountBits {w : ℕ} : ℕ → BitVec w → BitVec w → BitVec w
  | 0, _, acc => acc
  | d+1, x, acc => reverseCountBits d (x >>> 1) ((acc <<< 1) ||| (x &&& 1))

def countHeaderWord {w : ℕ} (d : ℕ) (x : BitVec w) : BitVec w :=
  (reverseCountBits d x 0 <<< (d+1)) ||| (((1:BitVec w) <<< d)-1)

end ExactPatternStream.PackedRAM
end

/- Stage.CountHeaderBuildRAM -/
section
namespace ExactPatternStream.PackedRAM
open DynBrooks MachineProof ImplementationProof

def buildCountHeaderCode : Program :=
  [.one 8,.bor 43 12 12,.bor 44 10 10,.sub 45 8 8,
   .sub 46 44 8,.bltz 46 12,.band 47 43 8,.shl 45 45 8,
   .bor 45 45 47,.shr 43 43 8,.bor 44 46 46,.jmp 4,
   .shl 47 8 10,.sub 47 47 8,.add 4 10 8,.shl 15 45 4,.bor 15 15 47,.add 4 4 10]

def buildCountHeaderCells : Finset ℕ := {4,8,15,43,44,45,46,47}

structure lemma92CountHeaderBuildRAM_BuildHeaderLoop {w : ℕ} (c : Config w) (d remaining : ℕ) (x acc : BitVec w) : Prop where
  pc : c.pc=4
  unit : c.mem 8=1
  width : (c.mem 10).toNat=d
  left : (c.mem 44).toNat=remaining
  value : c.mem 43=x
  accumulator : c.mem 45=acc

end ExactPatternStream.PackedRAM
end

/- Stage.CountHeaderStoreRAM -/
section
namespace ExactPatternStream.PackedRAM
open DynBrooks MachineProof HashProof ImplementationProof

def storeCountHeaderCode (entry : ℕ) : Program :=
  buildCountHeaderCode.map (offsetInstr entry)++putFieldCode

end ExactPatternStream.PackedRAM
end

/- Stage.CallerRegisterBank -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

def copyBank (src dst : ℕ) : ℕ → List Assignment
  | 0 => []
  | n+1 => copyBank src dst n ++ [⟨.or,dst+n,src+n,src+n⟩]

end ExactPatternStream.MachineProof
end

/- Stage.FirstCountHeaderInstall -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof PackedRAM HashProof

def firstCountSetup : List Assignment :=
  [⟨.or,12,2,2⟩,⟨.or,10,76,76⟩,⟨.or,2,66,66⟩,⟨.or,3,67,67⟩,⟨.sub,1,1,1⟩]

def firstCountCode (entry : ℕ) : Program :=
  (copyBank 0 96 48).map Assignment.instr ++ firstCountSetup.map Assignment.instr ++
  storeCountHeaderCode (entry+53) ++ (copyBank 96 0 48).map Assignment.instr

structure FirstCountAt (Q : Program) (entry : ℕ) : Prop where
  save : ∀ i < 48,Q[entry+i]?=(copyBank 0 96 48)[i]?.map Assignment.instr
  prep : ∀ i < 5,Q[entry+48+i]?=firstCountSetup[i]?.map Assignment.instr
  builder : AtBoundary Q buildCountHeaderCode (entry+53) 18
  store : ∀ i < 26,Q[entry+53+18+i]?=putFieldCode[i]?
  restore : ∀ i < 48,Q[entry+97+i]?=(copyBank 96 0 48)[i]?.map Assignment.instr

attribute [local irreducible] DynBrooks.run

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.WordWidthRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

def widthCode : Program :=
  [.one 0,.one 1,.one 2,.bltz 0 7,.add 0 0 0,.add 1 1 2,.jmp 3,.halt]

def lemma92WordWidthRAM_WidthAt {w : ℕ} (c : Config w) (j : ℕ) :=
  c.pc=3 ∧ c.mem 0=BitVec.ofNat w (2^j) ∧ c.mem 1=BitVec.ofNat w (j+1) ∧ c.mem 2=1

end ExactPatternStream.MachineProof
end

/- Stage.SeedFirstAddressLayout -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof PackedRAM

def firstAddressSum : List Assignment := [⟨.add,0,2,172⟩,⟨.add,0,0,171⟩]
def firstAddressCount : List Assignment :=
  [⟨.or,75,3,3⟩,⟨.one,1,0,0⟩,⟨.add,0,82,1⟩,⟨.add,0,0,1⟩]

def firstAddressCode (entry : ℕ) : Program :=
  (copyBank 0 80 5).map Assignment.instr ++ firstAddressSum.map Assignment.instr ++
  (clogCode.take 9).map (offsetInstr (entry+7)) ++ firstAddressCount.map Assignment.instr ++
  (clogCode.take 9).map (offsetInstr (entry+20)) ++ [.bor 76 3 3] ++
  (widthCode.take 7).map (offsetInstr (entry+30)) ++ firstRecordAddressOps.map Assignment.instr ++
  (copyBank 80 0 5).map Assignment.instr

structure FirstAddressAt (Q : Program) (entry : ℕ) : Prop where
  save : ∀ i < 5,Q[entry+i]?=(copyBank 0 80 5)[i]?.map Assignment.instr
  sum : ∀ i < 2,Q[entry+5+i]?=firstAddressSum[i]?.map Assignment.instr
  size : AtBoundary Q clogCode (entry+7) 9
  prepare : ∀ i < 4,Q[entry+16+i]?=firstAddressCount[i]?.map Assignment.instr
  count : AtBoundary Q clogCode (entry+20) 9
  cache : Q[entry+29]?=some (.bor 76 3 3)
  width : AtBoundary Q widthCode (entry+30) 7
  addresses : ∀ i < 16,Q[entry+37+i]?=firstRecordAddressOps[i]?.map Assignment.instr
  restore : ∀ i < 5,Q[entry+53+i]?=(copyBank 80 0 5)[i]?.map Assignment.instr

attribute [local irreducible] DynBrooks.run

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.FirstTrainedRecordOperands -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof PackedRAM

def firstTrainedRecordOps : List Assignment :=
  [⟨.or,20,66,66⟩,⟨.or,21,67,67⟩,⟨.or,22,68,68⟩,⟨.or,23,46,46⟩,
   ⟨.or,24,76,76⟩,⟨.one,71,0,0⟩,⟨.add,72,71,71⟩,⟨.mul,73,72,72⟩,
   ⟨.mul,26,73,73⟩,⟨.add,26,26,71⟩,⟨.add,73,73,71⟩,⟨.mul,26,26,73⟩,
   ⟨.mul,26,26,72⟩,⟨.mul,26,26,45⟩,⟨.mul,72,72,72⟩,⟨.add,72,72,72⟩,
   ⟨.mul,72,72,75⟩,⟨.add,73,76,76⟩,⟨.add,73,73,76⟩,⟨.add,73,73,72⟩,
   ⟨.mul,26,26,73⟩]

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.FirstRootWriterSetup -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof PackedRAM HashProof

def firstRootWriterCode : Program :=
  firstCopyCursorOps.map Assignment.instr ++ firstTrainedRecordOps.map Assignment.instr

attribute [local irreducible] DynBrooks.run

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.FirstRootWriterReady -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof PackedRAM HashProof

def firstRootSetupCode (entry : ℕ) : Program :=
  firstAddressCode entry ++ firstCountCode (entry+58) ++ firstRootWriterCode

structure FirstRootSetupAt (Q : Program) (entry : ℕ) : Prop where
  address : FirstAddressAt Q entry
  count : FirstCountAt Q (entry+58)
  cursor : ∀ i < 12,Q[entry+203+i]?=firstCopyCursorOps[i]?.map Assignment.instr
  writer : ∀ i < 21,Q[entry+215+i]?=firstTrainedRecordOps[i]?.map Assignment.instr

structure FirstRootWriterReady {w : ℕ} (c d : Config w) (σ m count D g base off : ℕ) : Prop where
  copy : CopyRegs d.mem 0 D (hashPrime (hashB σ m)) D 512 g base off (hashQ (hashB σ m)) 0
  hardware : (d.mem 20).toNat=w
  record : (d.mem 21).toNat=base
  payload : (d.mem 22).toNat=off
  raw : (d.mem 23).toNat=levelBits σ m 0
  countWidth : (d.mem 24).toNat=Nat.clog 2 (count+2)
  capacity : (d.mem 26).toNat=countHashBits σ m 0 count
  blank : ∀ tailWidth,HeaderImage d base 0 (countHeader count++List.replicate tailWidth false)
  suffix : ∀ i,(countHeader count).length ≤ i → readBit d.mem base i=false
  learner : ∀ i, i < 20 → d.mem i=c.mem i
  retained : ∀ i, 144 ≤ i → i < base → d.mem i=c.mem i
  savedHashWidth : (d.mem 141).toNat=hashB σ m
  savedLabelWidth : (d.mem 142).toNat=levelBits σ m 0

attribute [local irreducible] DynBrooks.run

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.TrainRecordMetadata -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks PackedRAM HashProof CounterProof

def trainMetadataOps : List Assignment :=
  [⟨.one,8,0,0⟩, ⟨.add,15,2,8⟩, ⟨.shl,15,15,24⟩,
   ⟨.add,9,24,8⟩, ⟨.shl,15,15,9⟩, ⟨.or,15,15,25⟩,
   ⟨.shl,15,15,23⟩, ⟨.or,15,15,0⟩, ⟨.shl,15,15,23⟩, ⟨.or,15,15,1⟩,
   ⟨.add,4,24,24⟩, ⟨.add,4,4,9⟩, ⟨.add,4,4,23⟩, ⟨.add,4,4,23⟩,
   ⟨.add,1,26,26⟩, ⟨.add,1,22,1⟩, ⟨.or,2,20,20⟩, ⟨.or,3,21,21⟩]

def trainMetadataCode : Program := trainMetadataOps.map Assignment.instr ++ putFieldCode

def trainMetadataBits (labelWidth count u v : ℕ) (boundary : Bool) : List Bool :=
  let depth := Nat.clog 2 (count+2)
  counterField labelWidth u ++ counterField labelWidth v ++
    counterField (Nat.clog 2 (2*(count+2))) boundary.toNat ++
    counterField depth 0 ++ counterField depth (count+1)

end ExactPatternStream.MachineProof
end

/- Stage.TrainRecordBoundary -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks PackedRAM HashProof CounterProof SoundProof

def trainBoundaryOps : List Assignment :=
  [⟨.one,8,0,0⟩,⟨.add,9,171,8⟩,⟨.xor,12,14,14⟩] ++
  eqOps 10 0 9 ++ eqOps 11 14 12 ++
  [⟨.and,12,0,8⟩,⟨.sub,25,8,10⟩,⟨.sub,25,25,12⟩,⟨.mul,25,25,11⟩,⟨.add,25,25,12⟩]

end ExactPatternStream.MachineProof
end

/- Stage.TrainRecordLocked -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks PackedRAM CounterProof SoundProof HashProof ImplementationProof OnlineReport

def trainLockedCode : Program := trainBoundaryOps.map Assignment.instr++trainMetadataCode

end ExactPatternStream.MachineProof
end

/- Stage.SeedCopyLoopLayout -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof PackedRAM HashProof CounterProof

def copyGuard (root : ℕ) : Program :=
  [.one 8,.sub 14 61 8,.bltz 14 root]

def copyHead (pre : Program) := pre ++ copyGuard (pre.length+75) ++ copyArgOps.map Assignment.instr
def copyBody (pre : Program) := indexedLookupCode (copyHead pre).length ++ recordPairCode
def copyTail (pre : Program) := copyNextOps.map Assignment.instr ++ [.jmp pre.length]
def copyProgram (pre post : Program) : Program := copyHead pre ++ copyBody pre ++ copyTail pre ++ post

def copyCells (base off q D w : ℕ) :=
  Finset.range 71 ∪ Finset.Icc (base+off/w) (base+(off+q*(2*D))/w+1)

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedRowInstallInline -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof PackedRAM HashProof CounterProof

def localCopyCode := copyProgram [] []

def lemma92SeedRowInstallInline_noExternal : Instr → Bool
  | .read _ | .write _ | .coin _ => false
  | _ => true

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.TrainRecordInitialized -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof PackedRAM CounterProof SoundProof HashProof OnlineReport

def initializeTrainedCode (entry : ℕ) : Program :=
  trainLockedCode++(localCopyCode.take 75).map (offsetInstr (entry+58))

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.ProjectionRegionBudget -/
section
namespace ExactPatternStream.HashProof
open ImplementationProof

def projectionRegionBits (D b : ℕ) : ℕ :=
  D * (4*hashQ b+2) + 4*hashQ b

def projectionJobBits (D b : ℕ) : ℕ :=
  (D+1)*(4*hashQ b+2)

end ExactPatternStream.HashProof
end

/- Stage.PrimeSearchRAM -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof

def primeSearchCode : Program :=
  [.one 2,.add 3 1 2,.add 4 2 2,
   .sub 5 3 4,.sub 5 5 2,.bltz 5 13,
   .umod 5 3 4,.sub 5 5 2,.bltz 5 11,
   .add 4 4 2,.jmp 3,.add 3 3 2,.jmp 2,.halt]

namespace PrimeSearch

def lemma92PrimeSearchRAM_Candidate {w : ℕ} (c : Config w) (z : ℕ) : Prop :=
  c.pc=2 ∧ c.mem 2=1 ∧ (c.mem 3).toNat=z
def lemma92PrimeSearchRAM_Trial {w : ℕ} (c : Config w) (z d : ℕ) : Prop :=
  c.pc=3 ∧ c.mem 2=1 ∧ (c.mem 3).toNat=z ∧ (c.mem 4).toNat=d
def lemma92PrimeSearchRAM_Found {w : ℕ} (c : Config w) (p : ℕ) : Prop := c.pc=13 ∧ (c.mem 3).toNat=p

end PrimeSearch
end ExactPatternStream.ImplementationProof
end

/- Stage.ResidualPrimeBoot -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof

def residualPowerOps : List Assignment :=
  [⟨.mul,1,2,2⟩,⟨.mul,1,1,1⟩,⟨.mul,1,1,1⟩,⟨.mul,1,1,1⟩,⟨.mul,1,1,1⟩]

def residualSamplerArgs : List Assignment := [⟨.or,17,3,3⟩,⟨.or,1,3,3⟩,⟨.one,2,0,0⟩]

def residualPrimeBootCode (entry : ℕ) : Program :=
  [.add 0 172 171] ++ (clogCode.take 9).map (offsetInstr (entry+1)) ++
  residualPowerOps.map Assignment.instr ++
  (primeSearchCode.take 13).map (offsetInstr (entry+15)) ++
  residualSamplerArgs.map Assignment.instr

structure ResidualPrimeBootAt (Q : Program) (entry : ℕ) : Prop where
  add : Q[entry]?=some (.add 0 172 171)
  logarithm : AtBoundary Q clogCode (entry+1) 9
  power : ∀ j < residualPowerOps.length,Q[entry+10+j]?=residualPowerOps[j]?.map Assignment.instr
  prime : AtBoundary Q primeSearchCode (entry+15) 13
  install : ∀ j < residualSamplerArgs.length,Q[entry+28+j]?=residualSamplerArgs[j]?.map Assignment.instr

end ExactPatternStream.ImplementationProof
end

/- Stage.HashPrimeThreshold -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof

def hashLengthOps : List Assignment := [⟨.add,0,3,3⟩,⟨.add,0,0,0⟩,⟨.add,0,0,0⟩]

def hashTrialOps : List Assignment :=
  [⟨.mul,1,2,2⟩,⟨.mul,1,1,1⟩,⟨.mul,1,1,1⟩,
   ⟨.one,4,0,0⟩,⟨.add,5,4,4⟩,⟨.div,1,1,5⟩,⟨.sub,1,1,4⟩]

end ExactPatternStream.ImplementationProof
end

/- Stage.SeedParameterLog -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof

def parameterLogCode (entry : ℕ) (prep : List Assignment) (dst : ℕ) : Program :=
  prep.map Assignment.instr ++ (clogCode.take 9).map (offsetInstr (entry+prep.length)) ++ [.bor dst 3 3]

structure ParameterLogAt (Q : Program) (entry : ℕ) (prep : List Assignment) (dst : ℕ) : Prop where
  prepare : ∀ i < prep.length,Q[entry+i]?=prep[i]?.map Assignment.instr
  logarithm : AtBoundary Q clogCode (entry+prep.length) 9
  save : Q[entry+prep.length+9]?=some (.bor dst 3 3)

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedParameterLogs -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof

def parameterSumOps : List Assignment := [⟨.add,0,172,171⟩]
def parameterLengthOps : List Assignment :=
  [⟨.add,12,12,12⟩,⟨.add,12,12,12⟩,⟨.add,12,12,12⟩,⟨.or,0,12,12⟩]
def parameterExponentOps : List Assignment := [⟨.one,2,0,0⟩,⟨.add,0,12,2⟩]
def parameterAlphabetOps : List Assignment := [⟨.one,2,0,0⟩,⟨.add,0,171,2⟩,⟨.add,0,0,2⟩]

def parameterLogsCode (entry : ℕ) : Program :=
  parameterLogCode entry parameterSumOps 12 ++
  parameterLogCode (entry+11) parameterLengthOps 9 ++
  parameterLogCode (entry+25) parameterExponentOps 10 ++
  parameterLogCode (entry+37) parameterAlphabetOps 14 ++
  (widthCode.take 7).map (offsetInstr (entry+50))

structure ParameterLogsAt (Q : Program) (entry : ℕ) : Prop where
  first : ParameterLogAt Q entry parameterSumOps 12
  precision : ParameterLogAt Q (entry+11) parameterLengthOps 9
  exponent : ParameterLogAt Q (entry+25) parameterExponentOps 10
  alphabet : ParameterLogAt Q (entry+37) parameterAlphabetOps 14
  width : AtBoundary Q widthCode (entry+50) 7

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedParameterPlacement -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof

def parameterOperands (primeCell : ℕ) : List Assignment :=
  [⟨.or,8,1,1⟩,⟨.or,1,primeCell,primeCell⟩,⟨.or,13,172,172⟩,⟨.one,2,0,0⟩,
   ⟨.add,4,9,2⟩,⟨.add,4,4,2⟩,⟨.add,4,4,2⟩,⟨.add,4,4,10⟩,
   ⟨.add,15,9,9⟩,⟨.add,15,15,15⟩,⟨.add,9,15,15⟩,⟨.add,15,9,9⟩]

def parameterCounts : List Assignment :=
  [⟨.one,2,0,0⟩,⟨.add,5,13,2⟩,⟨.add,5,5,2⟩,⟨.add,5,5,2⟩,
   ⟨.add,17,14,15⟩,⟨.add,17,17,4⟩,⟨.add,17,17,2⟩,⟨.add,17,17,2⟩,
   ⟨.mul,5,5,17⟩,⟨.add,17,9,9⟩,⟨.div,9,8,17⟩]

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedParameterMachine -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof

def parameterCode (entry primeCell : ℕ) : Program :=
  parameterLogsCode entry ++ (parameterOperands primeCell).map Assignment.instr ++
    parameterCounts.map Assignment.instr

structure ParameterAt (Q : Program) (entry primeCell : ℕ) : Prop where
  logs : ParameterLogsAt Q entry
  operands : ∀ j < 12,Q[entry+57+j]?=(parameterOperands primeCell)[j]?.map Assignment.instr
  counts : ∀ j < 11,Q[entry+69+j]?=parameterCounts[j]?.map Assignment.instr

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.FirstPublicRecordBounds -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof PackedRAM CounterProof HashProof

structure FirstRecordBounds (w σ m n c D : ℕ) : Prop where
  header : (countHeader c).length ≤ w
  metadata : 2*levelBits σ m 0 + 3*Nat.clog 2 (c+2)+1 ≤ w
  rounds : D ≤ 68*bigL σ m
  twice : 2*D < 2^w
  seedBits : hashQ (hashB σ m)*(2*D) ≤ countHashBits σ m 0 c
  bitEnd : (countHeader c).length + 2*countHashBits σ m 0 c < 2^w
  wordEnd : ∀ g, recordsBaseAfterSeeds 512 (68*bigL σ m) g +
    ((countHeader c).length + 2*countHashBits σ m 0 c)/w + 1 < 2^w

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.OnlineReportRAM -/
section
namespace ExactPatternStream.OnlineReport
open DynBrooks MachineProof ImplementationProof

def padFingerprintCode : Program :=
  [.one 6,.sub 10 9 8,
   .sub 7 5 6,.bltz 7 12,.sub 7 10 6,.bltz 7 12,
   .mul 4 4 1,.umod 4 4 3,.sub 5 5 6,.sub 10 10 6,.add 8 8 6,.jmp 2]

structure lemma92OnlineReportRAM_PadHead {w p : ℕ} (c : Config w) (a x : ZMod p) (r room seen : ℕ) : Prop where
  pc : c.pc=2
  one : c.mem 6=1#w
  base : (c.mem 1).toNat=a.val
  modulus : (c.mem 3).toNat=p
  value : (c.mem 4).toNat=x.val
  remaining : (c.mem 5).toNat=r
  space : (c.mem 10).toNat=room
  size : (c.mem 8).toNat=seen

end ExactPatternStream.OnlineReport
end

/- Stage.TrainingLeafRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof OnlineReport

def trainingLeafOps : List Assignment :=
  [⟨.mul, 5, 5, 16⟩, ⟨.add, 5, 5, 18⟩, ⟨.mod, 5, 5, 17⟩, ⟨.add, 4, 4, 8⟩]

def trainingLeafCode : Program := trainingLeafOps.map Assignment.instr

end ExactPatternStream.MachineProof
end

/- Stage.FirstPatternPacket -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof OnlineReport

def firstPatternPacketCode : Program := trainingLeafCode++trainingDoneCode

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainingInputRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

def trainingInputCode : Program := [.read 18,.sub 0 18 8]

end ExactPatternStream.MachineProof
end

/- Stage.TrainingDispatchRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

def trainingLockCode (stay promote : ℕ) : Program :=
  [.sub 24 10 8, .bltz 24 stay, .jmp promote]

end ExactPatternStream.MachineProof
end

/- Stage.PatternPhaseRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

def patternPhaseCode (again finish : ℕ) : Program :=
  [.sub 172 172 8, .sub 173 172 8, .bltz 173 finish, .jmp again]

end ExactPatternStream.MachineProof
end

/- Stage.PatternCountingControl -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof OnlineReport

def countingRoundCode (entry promote finish : ℕ) : Program :=
  trainingInputCode++firstPatternPacketCode++trainingLockCode (entry+25) promote++
    patternPhaseCode entry finish

attribute [local irreducible] DynBrooks.run

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainBootstrapRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

def trainBootstrapOps : List Assignment :=
  [⟨.or,6,171,171⟩,⟨.or,13,8,8⟩,⟨.sub,14,8,8⟩,⟨.add,15,172,8⟩,
   ⟨.add,15,15,8⟩,⟨.sub,3,8,8⟩,⟨.sub,4,8,8⟩,⟨.sub,5,8,8⟩,
   ⟨.sub,10,8,8⟩,⟨.sub,32,172,8⟩]

end ExactPatternStream.MachineProof
end

/- Stage.StreamHeaderRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

def streamHeaderCode : Program := [.read 170, .read 172, .read 171, .one 8]

end ExactPatternStream.MachineProof
end

/- Stage.FirstPatternRead -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof

def saveResidualOps : List Assignment := [⟨.or,16,3,3⟩,⟨.one,8,0,0⟩]

def firstPatternBootCode : Program :=
  streamHeaderCode ++ residualPrimeBootCode 4 ++ fieldCode 35 ++
    saveResidualOps.map Assignment.instr ++ trainBootstrapOps.map Assignment.instr

end ExactPatternStream.ImplementationProof

namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof MeasureTheory

end ExactPatternStream.ImplementationProof

namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof MeasureTheory
open scoped ENNReal

end ExactPatternStream.ImplementationProof
end

/- Stage.HashPrimeBoot -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof

def hashPrimeBootCode (entry lenReg sigmaReg : ℕ) : Program :=
  [.add 0 lenReg sigmaReg] ++ (clogCode.take 9).map (offsetInstr (entry+1)) ++
  hashLengthOps.map Assignment.instr ++ (clogCode.take 9).map (offsetInstr (entry+13)) ++
  hashTrialOps.map Assignment.instr ++ (primeSearchCode.take 13).map (offsetInstr (entry+29))

structure HashPrimeBootAt (Q : Program) (entry lenReg sigmaReg : ℕ) : Prop where
  add : Q[entry]?=some (.add 0 lenReg sigmaReg)
  logSum : AtBoundary Q clogCode (entry+1) 9
  scale : ∀ i < hashLengthOps.length,Q[entry+10+i]?=hashLengthOps[i]?.map Assignment.instr
  logLength : AtBoundary Q clogCode (entry+13) 9
  trial : ∀ i < hashTrialOps.length,Q[entry+22+i]?=hashTrialOps[i]?.map Assignment.instr
  prime : AtBoundary Q primeSearchCode (entry+29) 13

end ExactPatternStream.ImplementationProof
end

/- Stage.HashPrimeBootFrame -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof

def hashPrimeCallCode (entry lenReg sigmaReg bank dst : ℕ) : Program :=
  (copyBank 0 bank 6).map Assignment.instr ++
  hashPrimeBootCode (entry+6) lenReg sigmaReg ++ [.bor dst 3 3] ++
  (copyBank bank 0 6).map Assignment.instr

structure HashPrimeCallAt (Q : Program) (entry lenReg sigmaReg bank dst : ℕ) : Prop where
  save : ∀ j < 6,Q[entry+j]?=(copyBank 0 bank 6)[j]?.map Assignment.instr
  compute : HashPrimeBootAt Q (entry+6) lenReg sigmaReg
  publish : Q[entry+48]?=some (.bor dst 3 3)
  restore : ∀ j < 6,Q[entry+49+j]?=(copyBank bank 0 6)[j]?.map Assignment.instr

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternCountingPrefix -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof OnlineReport

structure CountingWait {w σ : ℕ} (p ph m dst entry used sampled : ℕ) (head : Fin σ)
    (R : Finset ℕ) (j : ℕ) (d : Config w) : Prop where
  pc : d.pc=entry
  input : d.input=[]
  output : d.output=[]
  cursor : d.coinPos=used
  probe : trainingProbeRep (packedLabelWord w σ m 0) d (.counting .guard (.raw head.val) j)
  clearCount : d.mem 4=0
  clearValue : d.mem 5=0
  unit : d.mem 8=1
  residual : (d.mem 17).toNat=p
  base : (d.mem 16).toNat=sampled
  prime : (d.mem dst).toNat=ph
  remaining : (d.mem 172).toNat=m-j
  rows : d.mem 14=0
  fuel : d.mem 15=BitVec.ofNat w (m+2)
  clock : d.mem 32=BitVec.ofNat w (m-1)
  written : d.written⊆R

attribute [local irreducible] DynBrooks.run

end ExactPatternStream.ImplementationProof
end

/- Stage.SeedParameterCache -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof

def storeParameterOps (base : ℕ) : List Assignment := [⟨.or,base+1,5,5⟩,⟨.or,base+2,9,9⟩]

def parameterCacheCode (entry bank base : ℕ) : Program :=
  (copyBank 0 bank 18).map Assignment.instr ++ parameterCode (entry+18) base ++
  (storeParameterOps base).map Assignment.instr ++ (copyBank bank 0 18).map Assignment.instr

structure ParameterCacheAt (Q : Program) (entry bank base : ℕ) : Prop where
  save : ∀ j < 18,Q[entry+j]?=(copyBank 0 bank 18)[j]?.map Assignment.instr
  calculate : ParameterAt Q (entry+18) base
  store : ∀ j < 2,Q[entry+98+j]?=(storeParameterOps base)[j]?.map Assignment.instr
  restore : ∀ j < 18,Q[entry+100+j]?=(copyBank bank 0 18)[j]?.map Assignment.instr

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedEmptyCursor -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof

def emptyCursorOps (cache paused : ℕ) : List Assignment :=
  let ptr := paused+7
  let free := paused+8
  [⟨.one,ptr,ptr,ptr⟩,⟨.add,free,ptr,ptr⟩,⟨.mul,ptr,free,free⟩,
   ⟨.mul,ptr,ptr,ptr⟩,⟨.mul,ptr,ptr,ptr⟩,⟨.mul,ptr,ptr,free⟩,
   ⟨.or,free,cache+2,cache+2⟩,⟨.xor,paused+10,ptr,ptr⟩]

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedRowInline -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof

def setup : Program := [.one 2,.sub 11 2 2,.mul 16 1 1,.add 8 9 11,.add 10 11 11]

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedVectorCompletion -/
section
namespace ExactPatternStream.ImplementationProof
open MeasureTheory
open scoped ENNReal

structure FilledDraw (w : ℕ) (S : Type*) [Fintype S] where
  base : TapeDraw w S
  run : Tape w → S × ℕ
  agrees : ∀ ω z, base.read ω=some z → run ω=z
  measurable : ∀ x U, MeasurableSet U → MeasurableSet
    {ω | (run ω).1=x ∧ afterWords (run ω).2 ω∈U}

namespace FilledDraw
universe u
variable {w : ℕ} {S T : Type u} [Fintype S] [Fintype T]

def fill (a : TapeDraw w S) [Inhabited S] : FilledDraw w S where
  base := a
  run ω := (a.read ω).getD (default,0)
  agrees := by intro ω z h; simp [h]
  measurable := by
    intro x U hU
    classical
    have mf := (a.successes_law Set.univ).1.compl
    let fail : Set (Tape w) := (a.successes Set.univ)ᶜ
    let extra : Set (Tape w) := if default=x then fail∩U else ∅
    have mex : MeasurableSet extra := by
      dsimp [extra]; split <;> first | exact mf.inter hU | exact MeasurableSet.empty
    have eqn : {ω | ((a.read ω).getD (default,0)).1=x ∧
          afterWords ((a.read ω).getD (default,0)).2 ω∈U} =
          readEvent a.read x U ∪ extra := by
      ext ω
      have zero : afterWords 0 ω=ω := by ext j; simp [afterWords]
      obtain h | ⟨⟨s,k⟩,h⟩ := Option.eq_none_or_eq_some (a.read ω)
      · by_cases hd : (default:S)=x <;>
          simp [readEvent,extra,fail,TapeDraw.mem_successes,h,hd,zero]
      · by_cases hd : (default:S)=x <;>
          simp [readEvent,extra,fail,TapeDraw.mem_successes,h,hd]
    rw [eqn]
    exact (a.law x U hU).1.union mex

def prod (a : FilledDraw w S) (b : FilledDraw w T) : FilledDraw w (S × T) where
  base := a.base.prod b.base
  run ω := let (x,k):=a.run ω
           let (y,l):=b.run (afterWords k ω)
           ((x,y),k+l)
  agrees := by
    intro ω z h
    change TapeDraw.prodRead a.base b.base ω=some z at h
    obtain ha | ⟨⟨s,k⟩,ha⟩:=Option.eq_none_or_eq_some (a.base.read ω)
    · simp [TapeDraw.prodRead,ha] at h
    obtain hb | ⟨⟨t,l⟩,hb⟩:=Option.eq_none_or_eq_some (b.base.read (afterWords k ω))
    · simp [TapeDraw.prodRead,ha,hb] at h
    · simpa [TapeDraw.prodRead,ha,hb,a.agrees _ _ ha,b.agrees _ _ hb] using
        (show ((s,t),k+l)=z by simpa [TapeDraw.prodRead,ha,hb] using h)
  measurable := by
    rintro ⟨x,y⟩ U hU
    let V : Set (Tape w) := {τ | (b.run τ).1=y ∧ afterWords (b.run τ).2 τ∈U}
    have m := a.measurable x V (b.measurable y U hU)
    convert m using 1
    ext ω
    have shift (k l : ℕ) : afterWords (k+l) ω = afterWords l (afterWords k ω) := by
      ext i; simp [afterWords,Nat.add_assoc]
    simp only [Set.mem_ofPred_eq,Prod.mk.injEq,V,and_assoc,shift]

def recode (a : FilledDraw w S) (e : S≃T) : FilledDraw w T where
  base := a.base.recode e
  run ω := (e (a.run ω).1,(a.run ω).2)
  agrees := by
    intro ω z h
    change (a.base.read ω).map _=some z at h
    obtain ha | ⟨⟨s,k⟩,ha⟩:=Option.eq_none_or_eq_some (a.base.read ω)
    · simp [ha] at h
    · simpa [a.agrees _ _ ha] using (show (e s,k)=z by simpa [ha] using h)
  measurable := by
    intro x U hU
    simpa only [← e.eq_symm_apply] using a.measurable (e.symm x) U hU

def unit (S : Type*) [Fintype S] [Unique S] : FilledDraw w S := fill (TapeDraw.unique S)

noncomputable def vector (a : FilledDraw w S) : (n : ℕ) → FilledDraw w (Fin n → S)
  | 0 => unit _
  | n+1 => (a.prod (a.vector n)).recode (Fin.consEquiv (fun _ => S))

end FilledDraw

noncomputable def filledSeedDraw (σ m pR w : ℕ) [NeZero pR]
    (hfit : hashPrime (hashB σ m) ≤ 2^w) (rfit : pR ≤ 2^w) :
    FilledDraw w (Seeds σ m × ZMod pR) :=
  let h := FilledDraw.fill (TapeDraw.word (fieldWord _ w hfit))
  let r := FilledDraw.fill (TapeDraw.word (fieldWord _ w rfit))
  let blocks := ((h.prod h).vector (blockLen σ m)).vector (m+2)
  (r.prod blocks).recode (Equiv.prodComm _ _)

end ExactPatternStream.ImplementationProof
end

/- Stage.SeedReady -/
section
namespace ExactPatternStream.ImplementationProof
open MeasureTheory
open scoped ENNReal

namespace TapeDraw
variable {w : ℕ} {S : Type*} [Fintype S] [Inhabited S]

def ready (a : TapeDraw w S) : Set (Tape w) :=
  ⋂ n : ℕ, ⋂ j : ℕ, (afterWords j) ⁻¹' (a.vector n).successes Set.univ

end TapeDraw
end ExactPatternStream.ImplementationProof
end

/- Stage.SeedFirstCursor -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof SeedRow

def firstCursorPrefix (bank cache paused : ℕ) : Program :=
  firstPatternBootCode++[.read 18,.sub 0 18 8]++hashPrimeCallCode 54 172 171 bank cache++
    parameterCacheCode 109 bank cache++(emptyCursorOps cache paused).map Assignment.instr

def firstCursorProgram (bank cache paused : ℕ) (post : Program) : Program :=
  firstPatternBootCode ++ [.read 18] ++ (.sub 0 18 8 ::
    (hashPrimeCallCode 54 172 171 bank cache ++ (parameterCacheCode 109 bank cache ++
      ((emptyCursorOps cache paused).map Assignment.instr++post))))

attribute [local irreducible] DynBrooks.run

end ExactPatternStream.ImplementationProof
end

/- Stage.SeedFirstBoundary -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof SeedRow OnlineReport

def firstSeededProgram (bank cache paused finish : ℕ) (post : Program) : Program :=
  firstCursorProgram bank cache paused (firstPatternPacketCode++(patternPhaseCode 259 finish++(.read 18::post)))

end ExactPatternStream.ImplementationProof
end

/- Stage.SeededPatternPromotion -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof OnlineReport SeedRow

def seededCountPrefix (bank cache paused finish : ℕ) : Program :=
  firstCursorPrefix bank cache paused++firstPatternPacketCode++patternPhaseCode 259 finish

def seededCountingProgram (bank cache paused promote finish : ℕ) (post : Program) : Program :=
  seededCountPrefix bank cache paused finish++countingRoundCode 259 promote finish++post

end ExactPatternStream.ImplementationProof
end

/- Stage.RootPromotionWidths -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof

def rootWidthInput : List Assignment := [⟨.or,46,172,172⟩,⟨.add,172,172,2⟩]
def rootWidthOutput : List Assignment :=
  [⟨.or,172,46,46⟩,⟨.or,46,14,14⟩,⟨.add,45,9,9⟩,
   ⟨.add,45,45,45⟩,⟨.add,45,45,45⟩,⟨.add,45,45,45⟩]

def rootWidthCode (entry bank : ℕ) : Program :=
  (copyBank 0 bank 18).map Assignment.instr ++ rootWidthInput.map Assignment.instr ++
    parameterLogsCode (entry+20) ++ rootWidthOutput.map Assignment.instr ++
    (copyBank bank 0 18).map Assignment.instr

structure RootWidthAt (Q : Program) (entry bank : ℕ) : Prop where
  save : ∀ j < 18,Q[entry+j]?=(copyBank 0 bank 18)[j]?.map Assignment.instr
  prep : ∀ j < 2,Q[entry+18+j]?=rootWidthInput[j]?.map Assignment.instr
  logs : ParameterLogsAt Q (entry+20)
  publish : ∀ j < 6,Q[entry+77+j]?=rootWidthOutput[j]?.map Assignment.instr
  restore : ∀ j < 18,Q[entry+83+j]?=(copyBank bank 0 18)[j]?.map Assignment.instr

attribute [local irreducible] DynBrooks.run

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedCountOperands -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof

def groupCountOps : List Assignment :=
  [⟨.one,6,0,0⟩,⟨.add,0,2,6⟩,⟨.add,0,0,6⟩,⟨.mul,0,0,46⟩,⟨.or,2,45,45⟩]

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedRowCachedSetup -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof

def loadParameterOps (base : ℕ) : List Assignment :=
  [⟨.or,1,base,base⟩,⟨.or,5,base+1,base+1⟩,⟨.or,9,base+2,base+2⟩]

def cachedSetupCode (base : ℕ) : Program := (loadParameterOps base).map Assignment.instr ++ setup

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedRowResumption -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof

def resumeRegisters (paused : ℕ) : List Assignment :=
  [⟨.or,7,paused+7,paused+7⟩,⟨.or,8,paused+8,paused+8⟩,
    ⟨.or,10,paused+10,paused+10⟩]

def resumeRowCode (cache paused : ℕ) : Program :=
  cachedSetupCode cache ++ (resumeRegisters paused).map Assignment.instr

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedCountedCode -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof

def countedRowCode (entry bank cache paused : ℕ) : Program :=
  (copyBank 0 bank 18).map Assignment.instr ++
  groupCountOps.map Assignment.instr ++
  (hashRoundCountCode.take 21).map (offsetInstr (entry+23)) ++
  resumeRowCode cache paused ++
  (code.take 31).map (offsetInstr (entry+55)) ++
  (copyBank 0 paused 18).map Assignment.instr ++
  (copyBank bank 0 18).map Assignment.instr

structure CountedRowAt (Q : Program) (entry bank cache paused : ℕ) : Prop where
  saveLearner : ∀ j < 18,Q[entry+j]?=(copyBank 0 bank 18)[j]?.map Assignment.instr
  operands : ∀ j < 5,Q[entry+18+j]?=groupCountOps[j]?.map Assignment.instr
  rounds : AtBoundary Q hashRoundCountCode (entry+23) 21
  recover : ∀ j < 11,Q[entry+44+j]?=(resumeRowCode cache paused)[j]?
  scan : AtBoundary Q code (entry+55) 31
  suspend : ∀ j < 18,Q[entry+86+j]?=(copyBank 0 paused 18)[j]?.map Assignment.instr
  returnLearner : ∀ j < 18,Q[entry+104+j]?=(copyBank bank 0 18)[j]?.map Assignment.instr

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.RecordArenaArithmetic -/
section
namespace ExactPatternStream.PackedRAM

def arenaWordFactor (old registerWidth : ℕ) : ℕ :=
  max (old+5) (max registerWidth 4)+3

end ExactPatternStream.PackedRAM
end

/- Stage.FirstAdaptivePromotion -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof OnlineReport SeedRow PackedRAM MeasureTheory

def firstAdaptiveLockPrefix (finish : ℕ) : Program :=
  seededCountPrefix 174 192 195 finish ++ countingRoundCode 259 288 finish

def firstAdaptiveRowPrefix (finish : ℕ) : Program :=
  firstAdaptiveLockPrefix finish ++ rootWidthCode 288 174

def firstAdaptiveProgram (finish : ℕ) (post : Program) : Program :=
  firstAdaptiveRowPrefix finish ++ countedRowCode (firstAdaptiveRowPrefix finish).length 174 192 195 ++ post

attribute [local irreducible] DynBrooks.run

def FirstAdaptivePromotionLaw (k : ℕ) (fields : {w : ℕ} → Config w → ℕ → ℕ → Prop) : Prop :=
    ∃ C : ℕ, ∀ {σ w : ℕ} (P T : List (Fin σ)) (finish : ℕ) (post : Program)
    (hm : 1 ≤ P.length) (lengths : P.length ≤ T.length) (small : T.length ≤ 2*P.length)
    (hn : 3 ≤ T.length) (alphabet : σ ≤ T.length^k) (wide : C*ell T.length ≤ w),
    let pr : ℕ := residualPrime T.length P.length σ
    letI : NeZero pr := ⟨(residualPrime T.length P.length σ).property.ne_zero⟩
    let p := hashPrime (hashB σ P.length)
    let g := w/(2*hashQ (hashB σ P.length))
    let Q := firstAdaptiveProgram finish post
    let head := P[0]'hm
    ∃ (hf : p ≤ 2^w) (rf : pr ≤ 2^w),
      let one := FilledDraw.fill (TapeDraw.word (fieldWord p w hf))
      let row := (one.prod one).vector (blockLen σ P.length)
      let residual := TapeDraw.word (fieldWord pr w rf)
      let Φ := fun ω => ((filledSeedDraw σ P.length pr w hf rf).run ω).1
      (∀ E : Set (Seeds σ P.length × ZMod pr),MeasurableSet (Φ ⁻¹' E) ∧
        coinMeasure w (Φ ⁻¹' E)=ENNReal.ofReal (unifProb (fun s => s∈E))) ∧
      ∀ᵐ ω ∂coinMeasure w, ∃ kR,residual.read ω=some ((Φ ω).2,kR) ∧
        ∀ j,1≤ j → ∀ live : j< P.length,(∀ h (hj : h< j),P[h]'(hj.trans live)=head) → P[j]≠head →
        let seed := (Φ ω).1
        let B := seededBuild P T seed
        let L := hashInputWidth σ P.length B 0
        let xs := List.ofFn (levelSeed seed 0 L)
        ∃ c setup ticks kRow v,streamState Q P T ω j=some c ∧
          let f := feed c [(streamWords P T).getD j 0]
          let start := run Q ω f setup
          let d := run Q ω start ticks
          let image : Packed := ⟨512,0,0,fun u => ((run Q ω start 18).mem u).toNat⟩
          let next := xs.foldl (fun st xy => st.push g (p*p) (digit xy)) image
          start.pc=389 ∧ d.pc=511 ∧ d.input=[] ∧ d.output=[] ∧
          (row.base.vector 1).read (afterWords kR ω)=some (v,kRow) ∧ d.coinPos=kR+kRow ∧
          trainingProbeRep (packedLabelWord w σ P.length 0) d
            (.fixed .guard (.raw head.val) j (.raw P[j].val)) ∧
          (d.mem 16).toNat=(Φ ω).2.val ∧ fields d P.length pr ∧
          (d.mem 172).toNat=P.length-j ∧ (d.mem 171).toNat=σ ∧ (d.mem 170).toNat=T.length ∧
          (d.mem 45).toNat=hashB σ P.length ∧ (d.mem 46).toNat=levelBits σ P.length 0 ∧
          (d.mem 192).toNat=p ∧ (d.mem 193).toNat=blockLen σ P.length ∧ (d.mem 194).toNat=g ∧
          (d.mem 202).toNat=next.addr ∧ (d.mem 203).toNat=g-next.used ∧
          (d.mem 205).toNat=next.value ∧ (∀ a,213 ≤ a → (d.mem a).toNat=next.mem a) ∧
          512 ≤ next.addr ∧ next.used < g ∧ next.value < (p*p)^next.used ∧
          g*next.addr+next.used=g*512+hashRounds L (hashB σ P.length) ∧
          ∀ t≤ setup+ticks,(run Q ω f t).written ⊆
            Finset.range 512 ∪ packedArea 512 ((68*bigL σ P.length/g+1)*w) w

structure FirstPromotionHeader {w : ℕ} (d : Config w) (m pr : ℕ) : Prop where
  modulus : (d.mem 17).toNat=pr
  clearCount : d.mem 4=0
  clearValue : d.mem 5=0
  one : d.mem 8=1
  root : d.mem 14=0
  fuel : d.mem 15=BitVec.ofNat w (m+2)
  remainingClock : d.mem 32=BitVec.ofNat w (m-1)

end ExactPatternStream.ImplementationProof
end

/- Stage.FirstRecordCode -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport

def firstRecordSave : Program := (copyBank 0 256 18).map Assignment.instr

def firstRecordCode (entry : ℕ) : Program :=
  firstRootSetupCode entry ++ firstRecordSave ++ initializeTrainedCode (entry+254)

end ExactPatternStream.ImplementationProof.SeedRow

namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow MeasureTheory

def firstPublicRecordProgram (finish : ℕ) (post : Program) : Program :=
  firstAdaptiveProgram finish (firstRecordCode 511 ++ post)

end ExactPatternStream.ImplementationProof
end

/- Stage.FirstPublicPrefix -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow MeasureTheory

def FirstRecordCursor {w : ℕ} (σ m pr : ℕ) [NeZero pr] (ω : Tape w) (x : ZMod pr)
    (position : ℕ) : Prop :=
  let p := hashPrime (hashB σ m)
  ∃ (hf : p ≤ 2^w) (rf : pr ≤ 2^w),
    let one := FilledDraw.fill (TapeDraw.word (fieldWord p w hf))
    let row := (one.prod one).vector (blockLen σ m)
    ∃ kR v kRow, (TapeDraw.word (fieldWord pr w rf)).read ω=some (x,kR) ∧
      (row.base.vector 1).read (afterWords kR ω)=some (v,kRow) ∧ position=kR+kRow

structure FirstRecordSampler {w : ℕ} (d : Config w) (σ m j g D : ℕ) : Prop where
  alphabet : (d.mem 171).toNat = σ
  remaining : (d.mem 172).toNat = m-j
  prime : (d.mem 192).toNat = hashPrime (hashB σ m)
  rowLength : (d.mem 193).toNat = blockLen σ m
  group : (d.mem 194).toNat = g
  heapStart : 512 ≤ (d.mem 202).toNat
  freePositive : 0 < (d.mem 203).toNat
  freeFits : (d.mem 203).toNat ≤ g
  activeFits : (d.mem 205).toNat < (hashPrime (hashB σ m)*hashPrime (hashB σ m))^(g-(d.mem 203).toNat)
  consumed : g*(d.mem 202).toNat+(g-(d.mem 203).toNat)=g*512+D
  hashWidth : (d.mem 141).toNat=hashB σ m
  labelWidth : (d.mem 142).toNat=levelBits σ m 0

def firstRecordArena (σ m n j w g : ℕ) : Finset ℕ :=
  let pairs := 68*bigL σ m
  let base := recordsBaseAfterSeeds 512 pairs g
  let bits := (countHeader j).length+countPayloadBits σ m n 0 j
  (Finset.range 512 ∪ packedArea 512 ((pairs/g+1)*w) w) ∪ guardedRecordArea base bits w

def FirstPublicRecordAt (k cw K : ℕ) : Prop := ∀ {σ : ℕ}
    (P T : List (Fin σ)) (finish : ℕ) (post : Program)
    (hm : 1 ≤ P.length), P.length ≤ T.length → T.length ≤ 2*P.length →
    3 ≤ T.length → σ ≤ T.length^k →
    let m := P.length
    let n := T.length
    let w := cw*ell n
    let pr : ℕ := residualPrime n m σ
    letI : NeZero pr := ⟨(residualPrime n m σ).property.ne_zero⟩
    let g := w/(2*hashQ (hashB σ m))
    let base := recordsBaseAfterSeeds 512 (68*bigL σ m) g
    let Q := firstPublicRecordProgram finish post
    let head := P[0]'hm
    ∃ Φ : (ℕ→BitVec w) → Seeds σ m × ZMod pr,
      (∃ (hf : hashPrime (hashB σ m)≤2^w) (rf : pr≤2^w), Φ=fun ω=>((filledSeedDraw σ m pr w hf rf).run ω).1) ∧
      (∀ E : Set (Seeds σ m × ZMod pr), MeasurableSet (Φ ⁻¹' E) ∧
        coinMeasure w (Φ ⁻¹' E)=ENNReal.ofReal (unifProb (fun s=> s∈E))) ∧
      ∀ᵐ ω ∂coinMeasure w, P ≠ List.replicate m head →
        let j := P.findIdx (fun a => decide (a ≠ head))
        let seed := (Φ ω).1
        let B := seededBuild P T seed
        let L := hashInputWidth σ m B 0
        let row := levelSeed seed 0 L
        let u := (lvl B 0).u
        let v := (lvl B 0).v
        let bits := (countHeader j).length+countPayloadBits σ m n 0 j
        ∃ c t, streamState Q P T ω j=some c ∧
          let f := feed c [(streamWords P T).getD j 0]
          let d := run Q ω f t
          d.pc=898 ∧ d.input=[] ∧ d.output=[] ∧
          HeaderImage d base 0 (countHeader j++firstRecordPayload (w:=w) n j row u v) ∧
          (∀ z,bits ≤ z → readBit d.mem base z=false) ∧
          d.mem 257=packedLabelWord w σ m 0 u ∧ d.mem 258=BitVec.ofNat w j ∧
          d.mem 256=packedLabelWord w σ m 0 v ∧ d.mem 262=packedLabelWord w σ m 0 .guard ∧
          (d.mem 272).toNat=(Φ ω).2.val ∧ (d.mem 273).toNat=pr ∧
          FirstRecordCursor σ m pr ω (Φ ω).2 d.coinPos ∧
          FirstRecordSampler d σ m j g (hashRounds L (hashB σ m)) ∧
          FirstPromotionStorage P T (Φ ω).1 d ∧
          d.written⊆firstRecordArena σ m n j w g ∧
          (∀ r,post[0]?=some (.read r) → streamState Q P T ω (j+1)=some d) ∧
          ∀ z ≤ t,(spaceBits w (run Q ω f z):ℝ) ≤ K*Real.logb 2 n*Real.logb 2 (Real.logb 2 n)

end ExactPatternStream.ImplementationProof
end

/- Stage.FirstRecordReadback -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof PackedRAM

def firstScanArgs : List Assignment :=
  [⟨.sub,1,1,1⟩,⟨.or,2,66,66⟩,⟨.or,3,67,67⟩,⟨.or,32,192,192⟩,
   ⟨.or,37,262,262⟩,⟨.or,39,257,257⟩,⟨.or,42,256,256⟩,⟨.or,43,258,258⟩]

def firstReadbackCode (entry : ℕ) : Program :=
  [.bor 2 258 258] ++ firstAddressCode (entry+1) ++ firstScanArgs.map Assignment.instr ++
    (scanCountCode.take 29).map (offsetInstr (entry+67))

structure FirstReadbackAt (Q : Program) (entry : ℕ) : Prop where
  load : Q[entry]?=some (.bor 2 258 258)
  address : FirstAddressAt Q (entry+1)
  args : ∀ j<8,Q[entry+59+j]?=firstScanArgs[j]?.map Assignment.instr
  scan : AtBoundary Q scanCountCode (entry+67) 29

structure ReadbackResult {w : ℕ} (c a : Config w) (j base logSize : ℕ) : Prop where
  offset : (a.mem 1).toNat=(countHeader j).length
  word : (a.mem 2).toNat=w
  heap : (a.mem 3).toNat=base
  depth : (a.mem 10).toNat=Nat.clog 2 (j+2)
  count : (a.mem 12).toNat=j
  prime : a.mem 32=c.mem 192
  head : a.mem 37=c.mem 262
  runLabel : a.mem 39=c.mem 257
  nextLabel : a.mem 42=c.mem 256
  runCount : a.mem 43=c.mem 258
  sizeLog : (a.mem 75).toNat=logSize
  frame : ∀ i,85 ≤ i → a.mem i=c.mem i

attribute [local irreducible] DynBrooks.run

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.FirstPublicReadback -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow MeasureTheory

def firstPublicReadbackProgram (finish : ℕ) (post : Program) : Program :=
  firstPublicRecordProgram finish (firstReadbackCode 898++post)

structure DecodedRoot {w σ m j base : ℕ} (z : Config w) (u v : Label) : Prop where
  offset : (z.mem 1).toNat=(countHeader j).length
  word : (z.mem 2).toNat=w
  heap : (z.mem 3).toNat=base
  depth : (z.mem 10).toNat=Nat.clog 2 (j+2)
  count : (z.mem 12).toNat=j
  prime : (z.mem 32).toNat=hashPrime (hashB σ m)
  head : z.mem 37=packedLabelWord w σ m 0 .guard
  runLabel : z.mem 39=packedLabelWord w σ m 0 u
  nextLabel : z.mem 42=packedLabelWord w σ m 0 v
  runCount : (z.mem 43).toNat=j
  sizeLog : (z.mem 75).toNat=Nat.clog 2 (m+σ)
  savedCount : (z.mem 258).toNat=j

attribute [local irreducible] DynBrooks.run

def FirstPublicReadbackAt (k cw K : ℕ) : Prop := ∀ {σ : ℕ}
    (P T : List (Fin σ)) (finish : ℕ) (post : Program) (hm : 1≤ P.length),
    P.length≤ T.length → T.length≤2*P.length → 3≤ T.length → σ≤ T.length^k →
    let m:=P.length
    let n:=T.length
    let w:=cw*ell n
    let pr : ℕ:=residualPrime n m σ
    letI : NeZero pr := ⟨(residualPrime n m σ).property.ne_zero⟩
    let g:=w/(2*hashQ (hashB σ m))
    let base:=recordsBaseAfterSeeds 512 (68*bigL σ m) g
    let Q:=firstPublicReadbackProgram finish post
    let head:=P[0]'hm
    ∃ Φ : (ℕ→BitVec w) → Seeds σ m × ZMod pr,
      (∃ (hf : hashPrime (hashB σ m)≤2^w) (rf : pr≤2^w), Φ=fun ω=>((filledSeedDraw σ m pr w hf rf).run ω).1) ∧
      (∀ E : Set (Seeds σ m × ZMod pr), MeasurableSet (Φ ⁻¹' E) ∧
        coinMeasure w (Φ ⁻¹' E)=ENNReal.ofReal (unifProb (fun s=> s∈E))) ∧
      ∀ᵐ ω ∂coinMeasure w, P ≠ List.replicate m head →
        let j:=P.findIdx (fun a=> decide (a≠head))
        let B:=seededBuild P T (Φ ω).1
        let L:=hashInputWidth σ m B 0
        let row:=levelSeed (Φ ω).1 0 L
        let u:=(lvl B 0).u
        let v:=(lvl B 0).v
        ∃ c t, streamState Q P T ω j=some c ∧
          let f:=feed c [(streamWords P T).getD j 0]
          let z:=run Q ω f t
          z.pc=994 ∧ z.input=[] ∧ z.output=[] ∧ DecodedRoot (σ:=σ) (m:=m) (j:=j) (base:=base) z u v ∧
          HeaderImage z base 0 (countHeader j++firstRecordPayload (w:=w) n j row u v) ∧
          (∀ i,(countHeader j).length+countPayloadBits σ m n 0 j ≤ i → readBit z.mem base i=false) ∧
          (z.mem 272).toNat=(Φ ω).2.val ∧ (z.mem 273).toNat=pr ∧
          FirstRecordCursor σ m pr ω (Φ ω).2 z.coinPos ∧
          FirstRecordSampler z σ m j g (hashRounds L (hashB σ m)) ∧
          FirstPromotionStorage P T (Φ ω).1 z ∧
          z.written⊆firstRecordArena σ m n j w g ∧
          (∀ r,post[0]?=some (.read r) → streamState Q P T ω (j+1)=some z) ∧
          ∀ h≤ t,(spaceBits w (run Q ω f h):ℝ) ≤ K*Real.logb 2 n*Real.logb 2 (Real.logb 2 n)

end ExactPatternStream.ImplementationProof
end

/- Stage.FirstHashOperands -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow

def firstHashLoad : List Assignment :=
  [⟨.or,45,141,141⟩,⟨.or,36,142,142⟩,⟨.one,50,0,0⟩,⟨.add,51,50,50⟩,
   ⟨.mul,52,51,51⟩,⟨.add,53,52,52⟩,⟨.mul,35,53,75⟩,⟨.mul,54,52,52⟩,
   ⟨.add,54,54,50⟩,⟨.add,55,52,50⟩,⟨.mul,54,54,55⟩,⟨.mul,54,54,52⟩,
   ⟨.mul,34,54,45⟩,⟨.add,54,43,51⟩,⟨.mul,46,54,36⟩]

structure HashWidths {w : ℕ} (z : Config w) (σ m j : ℕ) : Prop where
  bits : (z.mem 45).toNat=hashB σ m
  labelBits : (z.mem 36).toNat=levelBits σ m 0
  keyBits : (z.mem 46).toNat=(j+2)*levelBits σ m 0
  scale : z.mem 34=BitVec.ofNat w (340*hashB σ m)
  root : z.mem 35=BitVec.ofNat w (bigL σ m)

attribute [local irreducible] DynBrooks.run

end ExactPatternStream.ImplementationProof
end

/- Stage.FirstShortGroupValue -/
section
namespace ExactPatternStream.HashProof
open MachineProof SoundProof

def lemma92FirstShortGroupValue_repunit (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => lemma92FirstShortGroupValue_repunit B n*B+1

def lemma92FirstShortGroupValue_bitsValue (xs : List Bool) : ℕ := (BitVec.ofBoolListBE xs).toNat

end ExactPatternStream.HashProof
end

/- Stage.FirstShortGroupWord -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof SoundProof

attribute [local irreducible] DynBrooks.run

def firstShortGroupOps : List Assignment :=
  [⟨.one,37,0,0⟩, ⟨.mul,39,2,46⟩,
   ⟨.shl,40,37,39⟩, ⟨.sub,40,40,37⟩,
   ⟨.shl,59,37,46⟩, ⟨.sub,59,59,37⟩,
   ⟨.div,40,40,59⟩, ⟨.mul,40,1,40⟩,
   ⟨.shl,41,6,39⟩, ⟨.add,41,41,40⟩,
   ⟨.shl,41,41,46⟩, ⟨.add,41,41,0⟩,
   ⟨.add,39,39,46⟩, ⟨.add,39,39,46⟩,
   ⟨.sub,39,45,39⟩, ⟨.shl,41,41,39⟩]

end ExactPatternStream.HashProof
end

/- Stage.HashReturnSelect -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

def hashSizeTest : List Assignment :=
  [⟨.one,14,0,0⟩,⟨.add,16,45,14⟩,⟨.div,15,46,16⟩,⟨.sub,15,15,14⟩]
def longHashSetup : List Assignment := [⟨.add,16,14,14⟩,⟨.div,4,45,16⟩,⟨.mod,5,45,16⟩]
def shortHashSetup : List Assignment := [⟨.sub,5,45,46⟩]

def hashReturnSelectCode (entry shortDest longDest : ℕ) : Program :=
  hashSizeTest.map Assignment.instr ++ [.bltz 15 (entry+9)] ++
    longHashSetup.map Assignment.instr ++ [.jmp longDest] ++
    shortHashSetup.map Assignment.instr ++ [.jmp shortDest]

def hashSelectCells : Finset ℕ := {4,5,14,15,16}

end ExactPatternStream.HashProof
end

/- Stage.FirstDigestProgram -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow

def firstDigestShortArgs : List Assignment :=
  [⟨.or,6,37,37⟩,⟨.or,1,39,39⟩,⟨.or,0,42,42⟩,⟨.or,2,43,43⟩,⟨.or,46,36,36⟩]

def firstDigestCode (entry : ℕ) : Program :=
  firstHashLoad.map Assignment.instr ++ hashReturnSelectCode (entry+15) (entry+26) (entry+48) ++
  firstDigestShortArgs.map Assignment.instr ++ firstShortGroupOps.map Assignment.instr ++
  [.jmp (entry+2186)] ++ scannedLearnedCode (entry+48)

structure FirstDigestAt (Q : Program) (entry : ℕ) : Prop where
  load : ∀ i<15,Q[entry+i]?=firstHashLoad[i]?.map Assignment.instr
  select : ∀ i<11,Q[(entry+15)+i]?=(hashReturnSelectCode (entry+15) (entry+26) (entry+48))[i]?
  shortArgs : ∀ i<5,Q[(entry+26)+i]?=firstDigestShortArgs[i]?.map Assignment.instr
  shortHash : ∀ i<16,Q[(entry+31)+i]?=firstShortGroupOps[i]?.map Assignment.instr
  jump : Q[entry+47]?=some (.jmp (entry+2186))
  longHash : ScannedLearnedAt Q (entry+48)

noncomputable def firstDigestCells (w σ m j base : ℕ) : Finset ℕ :=
  let b:=hashB σ m
  let q:=hashQ b
  let d:=hashRounds ((j+2)*levelBits σ m 0) b
  let frames:=(countHeader j).length+countHashBits σ m 0 j
  countedGroupCells w b base (frames+(d*(4*q+2)+4*q)) frames d

attribute [local irreducible] DynBrooks.run

end ExactPatternStream.ImplementationProof
end

/- Stage.FirstRecordDigest -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow

def rootGroup (j : ℕ) (u v : Label) : List Label := .guard::(List.replicate j u++[v])

attribute [local irreducible] DynBrooks.run

end ExactPatternStream.ImplementationProof
end

/- Stage.FirstPublicDigest -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow MeasureTheory

def firstPublicDigestProgram (finish : ℕ) (post : Program) : Program :=
  firstPublicReadbackProgram finish (firstDigestCode 994++post)

def FirstPublicDigestAt (k cw K : ℕ) : Prop := ∀ {σ : ℕ}
    (P T : List (Fin σ)) (finish : ℕ) (post : Program) (hm : 1≤ P.length),
    P.length≤ T.length → T.length≤2*P.length → 3≤ T.length → σ≤ T.length^k →
    let m:=P.length
    let n:=T.length
    let w:=cw*ell n
    let pr : ℕ:=residualPrime n m σ
    letI : NeZero pr := ⟨(residualPrime n m σ).property.ne_zero⟩
    let g:=w/(2*hashQ (hashB σ m))
    let Q:=firstPublicDigestProgram finish post
    let head:=P[0]'hm
    ∃ Φ : (ℕ→BitVec w) → Seeds σ m × ZMod pr,
      (∃ (hf : hashPrime (hashB σ m)≤2^w) (rf : pr≤2^w), Φ=fun ω=>((filledSeedDraw σ m pr w hf rf).run ω).1) ∧
      (∀ E : Set (Seeds σ m × ZMod pr), MeasurableSet (Φ ⁻¹' E) ∧
        coinMeasure w (Φ ⁻¹' E)=ENNReal.ofReal (unifProb (fun s=> s∈E))) ∧
      ∀ᵐ ω ∂coinMeasure w, P≠List.replicate m head →
        let j:=P.findIdx (fun a=> decide (a≠head))
        let B:=seededBuild P T (Φ ω).1
        let u:=(lvl B 0).u
        let v:=(lvl B 0).v
        let r:=seededF (Φ ω).1 0 u v j (rootGroup j u v)
        ∃ c t, streamState Q P T ω j=some c ∧
          let f:=feed c [(streamWords P T).getD j 0]
          let z:=run Q ω f t
          z.pc=3180 ∧ z.input=[] ∧ z.output=[] ∧
          (lvl B 1).P.head?.map ParseTree.label=some (.node r.1 r.2.1 r.2.2) ∧
          (z.mem 41).toNat=(BitVec.ofBoolListBE r.1).toNat ∧
          (z.mem 258).toNat=j ∧ (z.mem 272).toNat=(Φ ω).2.val ∧ (z.mem 273).toNat=pr ∧
          FirstRecordCursor σ m pr ω (Φ ω).2 z.coinPos ∧
          FirstRecordSampler z σ m j g (hashRounds ((j+2)*levelBits σ m 0) (hashB σ m)) ∧
          FirstPromotionStorage P T (Φ ω).1 z ∧
          z.written⊆firstRecordArena σ m n j w g ∧
          (∀ a,post[0]?=some (.read a) → streamState Q P T ω (j+1)=some z) ∧
          ∀ h≤ t,(spaceBits w (run Q ω f h):ℝ) ≤ K*Real.logb 2 n*Real.logb 2 (Real.logb 2 n)

attribute [local irreducible] DynBrooks.run

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainedPositiveHash -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport HashProof SeedRow

structure PositiveHashScan {w : ℕ} (σ m j count base start : ℕ) (h u v : Label) (a : Config w) : Prop where
  ptr : a.mem 1=BitVec.ofNat w start
  word : (a.mem 2).toNat=w
  heap : (a.mem 3).toNat=base
  depth : a.mem 10=BitVec.ofNat w (Nat.clog 2 (count+2))
  counter : a.mem 12=BitVec.ofNat w count
  scale : a.mem 34=BitVec.ofNat w (340*hashB σ m)
  root : a.mem 35=0
  labelSize : (a.mem 36).toNat=levelBits σ m j
  prime : (a.mem 32).toNat=hashPrime (hashB σ m)
  head : a.mem 37=packedLabelWord w σ m j h
  repeated : a.mem 39=packedLabelWord w σ m j u
  lastLabel : a.mem 42=packedLabelWord w σ m j v
  countWord : (a.mem 43).toNat=count

attribute [local irreducible] DynBrooks.run

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainedScannedParent -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport HashProof

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

def keepScanProbe : List Assignment :=
  [⟨.or,300,37,37⟩,⟨.or,301,39,39⟩,⟨.or,302,42,42⟩,⟨.or,303,43,43⟩]

def restoreScanProbe : List Assignment :=
  [⟨.or,6,300,300⟩,⟨.one,3,0,0⟩,⟨.or,1,301,301⟩,⟨.or,2,303,303⟩,⟨.or,0,302,302⟩]

def scannedParentCode (e : ℕ) : Program :=
  keepScanProbe.map Assignment.instr ++ scannedLearnedCode (e+4) ++ restoreScanProbe.map Assignment.instr ++
    trainedFullParentCode (e+2147)

structure ScannedParentAt (Q : Program) (e : ℕ) : Prop where
  save : ∀ j<4,Q[e+j]?=keepScanProbe[j]?.map Assignment.instr
  scan : ScannedLearnedAt Q (e+4)
  restore : ∀ j<5,Q[e+2142+j]?=restoreScanProbe[j]?.map Assignment.instr
  pack : ∀ j<134,Q[e+2147+j]?=(trainedFullParentCode (e+2147))[j]?

attribute [local irreducible] DynBrooks.run

def PromotionKeeps (r base : ℕ) : Prop :=
  (r=75 ∨ 128≤ r) ∧ (r<300 ∨ 313< r) ∧ r< base

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainedParentArena -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport HashProof SeedRow

def trainedParentArena (w σ m n : ℕ) (B : List Level) (height : ℕ) : Finset ℕ :=
  let g:=w/(2*hashQ (hashB σ m))
  let pairs:=68*bigL σ m
  let base:=recordsBaseAfterSeeds 512 pairs g
  (Finset.range 512∪packedArea 512 ((pairs/g+1)*w) w)∪guardedRecordArea base (trainedHeapBits σ m n B height) w

end ExactPatternStream.ImplementationProof
end

/- Stage.PromotionScannerRegisters -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport HashProof SeedRow

def capturePromotionOps : List Assignment :=
  [⟨.or,304,6,6⟩,⟨.or,305,1,1⟩,⟨.or,306,0,0⟩,⟨.or,307,2,2⟩,
   ⟨.or,308,20,20⟩,⟨.or,309,21,21⟩,⟨.or,310,22,22⟩,⟨.or,311,23,23⟩,⟨.or,312,24,24⟩,⟨.or,313,62,62⟩]

structure PromotionScanSaved {w : ℕ} (σ m j count base off : ℕ) (head u v : Label) (c : Config w) : Prop where
  first : c.mem 304=packedLabelWord w σ m j head
  repeated : c.mem 305=packedLabelWord w σ m j u
  lastLabel : c.mem 306=packedLabelWord w σ m j v
  lengthWord : c.mem 307=BitVec.ofNat w count
  machineWidth : (c.mem 308).toNat=w
  heap : (c.mem 309).toNat=base
  offset : (c.mem 310).toNat=off
  labelWidth : (c.mem 311).toNat=levelBits σ m j
  depth : (c.mem 312).toNat=Nat.clog 2 (count+2)
  prime : (c.mem 313).toNat=hashPrime (hashB σ m)

def enterPromotionScanOps : List Assignment :=
  [⟨.or,1,310,310⟩,⟨.or,2,308,308⟩,⟨.or,3,309,309⟩,⟨.or,10,312,312⟩,⟨.or,12,307,307⟩,
   ⟨.or,36,311,311⟩,⟨.or,32,313,313⟩,⟨.or,37,304,304⟩,⟨.or,39,305,305⟩,
   ⟨.or,42,306,306⟩,⟨.or,43,307,307⟩,⟨.one,50,0,0⟩,⟨.add,51,50,50⟩,
   ⟨.mul,52,51,51⟩,⟨.mul,54,52,52⟩,⟨.add,54,54,50⟩,⟨.add,55,52,50⟩,⟨.mul,54,54,55⟩,
   ⟨.mul,54,54,52⟩,⟨.mul,34,54,141⟩,⟨.xor,35,50,50⟩]

end ExactPatternStream.ImplementationProof
end

/- Stage.CountHeaderFromCountRAM -/
section
namespace ExactPatternStream.PackedRAM
open DynBrooks MachineProof ImplementationProof

def saveHeaderArgs : List Assignment :=
  [⟨.or,43,1,1⟩, ⟨.or,44,2,2⟩, ⟨.or,45,3,3⟩,
   ⟨.one,8,0,0⟩, ⟨.add,0,12,8⟩, ⟨.add,0,0,8⟩]

def restoreHeaderArgs : List Assignment :=
  [⟨.or,10,3,3⟩, ⟨.or,1,43,43⟩, ⟨.or,2,44,44⟩, ⟨.or,3,45,45⟩]

def widthPrepCells : Finset ℕ :=
  regCells saveHeaderArgs ∪ Finset.range 5 ∪ regCells restoreHeaderArgs

def appendHeaderFromCount (pre post : Program) : Program :=
  let a := pre++saveHeaderArgs.map Assignment.instr
  let b := a++(clogCode.take 9).map (offsetInstr a.length)
  let c := b++restoreHeaderArgs.map Assignment.instr
  c++storeCountHeaderCode c.length++post

end ExactPatternStream.PackedRAM
end

/- Stage.TrainRecordAllocation -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof PackedRAM HashProof

def allocateHeaderArgs : List Assignment :=
  [⟨.or,12,2,2⟩,⟨.one,8,0,0⟩,⟨.add,1,24,24⟩,⟨.add,1,1,8⟩,
   ⟨.sub,1,22,1⟩,⟨.or,2,20,20⟩,⟨.or,3,21,21⟩]

def lemma92TrainRecordAllocation_allocSave := (copyBank 0 80 48).map Assignment.instr
def lemma92TrainRecordAllocation_allocRestore := (copyBank 80 0 48).map Assignment.instr
def lemma92TrainRecordAllocation_allocArgs := allocateHeaderArgs.map Assignment.instr
def lemma92TrainRecordAllocation_allocPrefix (pre : Program) := pre++lemma92TrainRecordAllocation_allocSave++lemma92TrainRecordAllocation_allocArgs

def allocateTrainedProgram (pre post : Program) :=
  appendHeaderFromCount (lemma92TrainRecordAllocation_allocPrefix pre) (lemma92TrainRecordAllocation_allocRestore++post)

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.PromotionInstallFrame -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport HashProof SeedRow

def promotionInstallCells (w base header off cap q d : ℕ) : Finset ℕ :=
  (Finset.range 48∪Finset.Ico 80 128∪putFieldCells base header w)∪
  (insert 25 (putFieldCells base (off+2*cap) w)∪copyCells base off q d w)

def promotionCapturePrefix (pre : Program) : Program := pre++capturePromotionOps.map Assignment.instr

def promotionInstalledPrefix (pre : Program) : Program :=
  let first:=allocateTrainedProgram (promotionCapturePrefix pre) []
  first++initializeTrainedCode first.length

def promotionScannerPrefix (pre : Program) : Program :=
  promotionInstalledPrefix pre++enterPromotionScanOps.map Assignment.instr

def promotePackedProgram (pre post : Program) : Program :=
  let front:=promotionScannerPrefix pre
  front++scannedParentCode front.length++post

end ExactPatternStream.ImplementationProof
end

/- Stage.PromotionSeedSource -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport HashProof SeedRow

structure PromotionMachineLimits (w σ m j count off base : ℕ) : Prop where
  word : 4≤ w
  metadata : 2*levelBits σ m j+3*Nat.clog 2 (count+2)+1≤ w
  countFits : count<2^w
  cursor : off+2*countHashBits σ m j count<2^w
  addr : base+(off+2*countHashBits σ m j count)/w+1<2^w
  groupPos : 0< w/(2*hashQ (hashB σ m))
  groupFits : 2*(w/(2*hashQ (hashB σ m)))<2^w
  primeSquare : hashPrime (hashB σ m)*hashPrime (hashB σ m)<2^w
  rounds : 2*hashRounds ((count+2)*levelBits σ m j) (hashB σ m)<2^w
  seedStop : off+hashQ (hashB σ m)*(2*hashRounds ((count+2)*levelBits σ m j) (hashB σ m))<2^w
  digitWidth : 2*hashQ (hashB σ m)≤ w
  primeBits : hashPrime (hashB σ m)≤2^hashQ (hashB σ m)
  used : hashQ (hashB σ m)*(2*hashRounds ((count+2)*levelBits σ m j) (hashB σ m))≤ countHashBits σ m j count
  seedAddr : base+(off+hashQ (hashB σ m)*(2*hashRounds ((count+2)*levelBits σ m j) (hashB σ m)))/w+1<2^w

end ExactPatternStream.ImplementationProof
end

/- Stage.PromotionInstallFromLock -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport HashProof SeedRow

structure PromotionRegisterInput {w : ℕ} (σ m j count base off : ℕ) (head u v : Label) (c : Config w) : Prop where
  probe : trainingProbeRep (packedLabelWord w σ m j) c (.fixed head u count v)
  word : (c.mem 20).toNat=w
  heap : (c.mem 21).toNat=base
  offset : (c.mem 22).toNat=off
  labelWidth : (c.mem 23).toNat=levelBits σ m j
  depth : (c.mem 24).toNat=Nat.clog 2 (count+2)
  hashCap : (c.mem 26).toNat=countHashBits σ m j count
  level : (c.mem 14).toNat=j
  alphabet : (c.mem 171).toNat=σ

noncomputable def promotionSourceMemory {σ m : ℕ} (seed : Seeds σ m) (B : List Level)
    (height g : ℕ) (initial : ℕ→ℕ) (a : ℕ) : ℕ :=
  let p:=hashPrime (hashB σ m)
  let origin : Packed:=⟨512,0,0,initial⟩
  ((promotionSeedPairs seed B height).foldl (fun state pair=> state.push g (p*p) (digit pair)) origin).mem a

attribute [local irreducible] DynBrooks.run
set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

end ExactPatternStream.ImplementationProof
end

/- Stage.PromotionFromLock -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport HashProof SeedRow

def PromotionReady {σ w : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length) (j : ℕ)
    (c : Config w) (payload : ℕ→List Bool) (initial : ℕ→ℕ) : Prop :=
  let m:=P.length
  let n:=T.length
  let B:=seededBuild P T seed
  let L:=lvl B j
  let counts:=trainedCounts B
  let p:=hashPrime (hashB σ m)
  let q:=hashQ (hashB σ m)
  let g:=w/(2*q)
  let base:=recordsBaseAfterSeeds 512 (68*bigL σ m) g
  let off:=trainedPayloadStart σ m n B j
  let d:=hashRounds (hashInputWidth σ m B j) (hashB σ m)
  let k:=(promotionSeedPairs seed B j).length
  PromotionRegisterInput σ m j L.c base off (patternHead L) L.u L.v c ∧
    CopyRegs c.mem 0 d p (k+d) 512 g base off q k ∧
    (∀ a< j,(payload a).length=countPayloadBits σ m n a (counts a)) ∧
    HeaderImage c base 0 (countRecordHeap j counts payload) ∧
    (∀ a,trainedHeapBits σ m n B j≤ a → readBit c.mem base a=false) ∧
    (∀ a,512≤ a → a< base → (c.mem a).toNat=promotionSourceMemory seed B (j+1) g initial a) ∧
    (c.mem 141).toNat=hashB σ m ∧ (c.mem 75).toNat=Nat.clog 2 (m+σ)

attribute [local irreducible] DynBrooks.run
set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

def PackedPromotionAt (k cw K : ℕ) : Prop := ∀ {σ : ℕ} (P T : List (Fin σ))
    (seed : Seeds σ P.length) (pre post : Program),1≤ P.length → P.length≤ T.length → T.length≤2*P.length →
    3≤ T.length → σ≤ T.length^k → ∀ i,i+1< topIndex (seededBuild P T seed) →
    let m:=P.length
    let n:=T.length
    let B:=seededBuild P T seed
    let j:=i+1
    let D:=lvl B (j+1)
    let w:=cw*ell n
    let Q:=promotePackedProgram pre post
    let g:=w/(2*hashQ (hashB σ m))
    let base:=recordsBaseAfterSeeds 512 (68*bigL σ m) g
    ∀ (coins : ℕ→BitVec w) (c : Config w) (payload : ℕ→List Bool) (initial : ℕ→ℕ),
    c.pc=pre.length → PromotionReady P T seed j c payload initial →
    c.written⊆trainedParentArena w σ m n B j →
    ∃ t,let z:=run Q coins c t
      z.pc=pre.length+2611 ∧ z.mem 37=packedLabelWord w σ m (j+1) (patternHead D) ∧
      z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
      (∀ r,PromotionKeeps r base → z.mem r=c.mem r) ∧
      PromotionHeapImage P T seed j z payload ∧
      ∀ s≤ t,(run Q coins c s).written⊆trainedParentArena w σ m n B (j+1) ∧
        (spaceBits w (run Q coins c s):ℝ)≤ K*Real.logb 2 n*Real.logb 2 (Real.logb 2 n) ∧
        ∀ a,512≤ a → a< base → (run Q coins c s).mem a=c.mem a

end ExactPatternStream.ImplementationProof
end

/- Stage.PromotionCopyCursors -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow

def savePromotionCursorOps : List Assignment :=
  [⟨.or,315,202,202⟩,⟨.or,316,203,203⟩,⟨.or,45,141,141⟩,⟨.or,46,23,23⟩]

def promotionCopyCursorOps : List Assignment :=
  [⟨.one,64,0,0⟩,⟨.add,64,64,64⟩,⟨.mul,64,64,64⟩,⟨.mul,64,64,64⟩,⟨.mul,64,64,64⟩,⟨.add,64,64,64⟩,
   ⟨.xor,60,60,60⟩,⟨.or,62,192,192⟩,⟨.or,65,194,194⟩,⟨.or,66,20,20⟩,⟨.or,67,21,21⟩,⟨.or,68,22,22⟩,
   ⟨.one,69,0,0⟩,⟨.add,69,69,69⟩,⟨.div,69,141,69⟩,
   ⟨.sub,70,315,64⟩,⟨.mul,70,65,70⟩,⟨.sub,63,65,316⟩,⟨.add,70,70,63⟩,
   ⟨.sub,61,202,64⟩,⟨.mul,61,65,61⟩,⟨.sub,63,65,203⟩,⟨.add,63,61,63⟩,⟨.sub,61,63,70⟩]

def promotionOriginWord (w : ℕ) : BitVec w :=
  let t : BitVec w:=1+1
  let u:=t*t
  let v:=u*u
  let s:=v*v
  s+s

set_option maxRecDepth 5000
set_option maxHeartbeats 1100000

end ExactPatternStream.ImplementationProof
end

/- Stage.PromotionSampledState -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow

structure PromotionPackedAgreement (a b : Packed) (base : ℕ) : Prop where
  addr : a.addr=b.addr
  used : a.used=b.used
  value : a.value=b.value
  memory : ∀ r,512≤ r → r< base → a.mem r=b.mem r

end ExactPatternStream.ImplementationProof
end

/- Stage.PromotionSampleSite -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow

def promotionSampleEntry (pre : Program) : Program:=pre++savePromotionCursorOps.map Assignment.instr
def promotionSampleReturn (pre : Program) : Program:=
  let start:=promotionSampleEntry pre
  start++countedRowCode start.length 174 192 195
def promotionSampleExit (pre : Program) : Program:=promotionSampleReturn pre++promotionCopyCursorOps.map Assignment.instr
def sampledPromotionProgram (pre post : Program) : Program:=promotePackedProgram (promotionSampleExit pre) post

def promotionLiveRegisters : Finset ℕ:={0,1,2,3,6,14,20,21,22,23,24,26,171}

end ExactPatternStream.ImplementationProof
end

/- Stage.PromotionSampleParent -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow

def PromotionSamplingReady {σ w : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length) (j : ℕ)
    (c : Config w) (payload : ℕ→List Bool) (initial : ℕ→ℕ) : Prop :=
  let m:=P.length
  let n:=T.length
  let B:=seededBuild P T seed
  let L:=lvl B j
  let g:=w/(2*hashQ (hashB σ m))
  let base:=recordsBaseAfterSeeds 512 (68*bigL σ m) g
  let off:=trainedPayloadStart σ m n B j
  PromotionRegisterInput σ m j L.c base off (patternHead L) L.u L.v c ∧
    (∀ a< j,(payload a).length=countPayloadBits σ m n a (trainedCounts B a)) ∧
    HeaderImage c base 0 (countRecordHeap j (trainedCounts B) payload) ∧
    (∀ a,trainedHeapBits σ m n B j≤ a → readBit c.mem base a=false) ∧
    PausedPromotionSource c g base (promotionPackedState seed B j g initial) ∧
    (c.mem 192).toNat=hashPrime (hashB σ m) ∧ (c.mem 193).toNat=blockLen σ m ∧ (c.mem 194).toNat=g ∧
    (c.mem 141).toNat=hashB σ m ∧ (c.mem 75).toNat=Nat.clog 2 (m+σ)

attribute [local irreducible] DynBrooks.run
set_option maxRecDepth 6400
set_option maxHeartbeats 1800000

def SampledLockParentAt (k cw K : ℕ) : Prop := ∀ {σ pR : ℕ} [NeZero pR]
    (P T : List (Fin σ)) (pre post : Program) (hm : 1≤ P.length) (mn : P.length≤ T.length)
    (twice : T.length≤2*P.length) (hn : 3≤ T.length) (alpha : σ≤ T.length^k),
    let m:=P.length
    let n:=T.length
    let w:=cw*ell n
    let p:=hashPrime (hashB σ m)
    let g:=w/(2*hashQ (hashB σ m))
    let base:=recordsBaseAfterSeeds 512 (68*bigL σ m) g
    ∀ (hf : p≤2^w) (rf : pR≤2^w),
    let one:=FilledDraw.fill (TapeDraw.word (fieldWord p w hf))
    let pair:=one.prod one
    let row:=pair.vector (blockLen σ m)
    let Q:=sampledPromotionProgram pre post
    ∀ (ω : Tape w),ω∈pair.base.ready →
    let seed:=((filledSeedDraw σ m pR w hf rf).run ω).1.1
    let B:=seededBuild P T seed
    ∀ i,let j:=i+1
      j< topIndex B → ∀ (c : Config w) (x : ZMod pR) (kR : ℕ) (v : Fin j→_) (kRows : ℕ)
        (payload : ℕ→List Bool) (initial : ℕ→ℕ),
      c.pc=pre.length → PromotionSamplingReady P T seed j c payload initial →
      c.written⊆trainedParentArena w σ m n B j → c.coinPos=kR+kRows →
      (TapeDraw.word (fieldWord pR w rf)).read ω=some (x,kR) →
      (row.base.vector j).read (afterWords kR ω)=some (v,kRows) →
      ∃ t kNew vNew,let z:=run Q ω c t
        z.pc=pre.length+2761 ∧ z.mem 37=packedLabelWord w σ m (j+1) (patternHead (lvl B (j+1))) ∧
        z.input=c.input ∧ z.output=c.output ∧ z.coinPos=kR+kNew ∧
        (row.base.vector (j+1)).read (afterWords kR ω)=some (vNew,kNew) ∧
        PausedPromotionSource z g base (promotionPackedState seed B (j+1) g initial) ∧
        (∀ r,(r=75 ∨ 128≤ r) → (r<174 ∨ 192≤ r ∧ r<195 ∨ 213≤ r ∧ r<512) →
          (r<300 ∨ 316< r) → z.mem r=c.mem r) ∧
        PromotionHeapImage P T seed j z payload ∧
        ∀ u≤ t,(run Q ω c u).written⊆trainedParentArena w σ m n B (j+1) ∧
          (spaceBits w (run Q ω c u):ℝ)≤ K*Real.logb 2 n*Real.logb 2 (Real.logb 2 n)

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainingBank -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport Dispatch

abbrev PatternBank (S : Type) := List (FlatStage LeafItem S)
abbrev TrainingEvents := List (LevelEvent LeafItem Label)

structure LearnedRow where
  index : ℕ
  width : ℕ
  head : Label
  symbol : Label
  count : ℕ
  next : Label

abbrev RowInstaller (S : Type) := LearnedRow → FlatStage LeafItem S × Label

structure TopRegisters (p : ℕ) where
  fuel : ℕ
  index : ℕ
  width : ℕ
  probe : Probe
  digest : ℕ×ZMod p

structure LearnedResult (p : ℕ) where
  rows : List LearnedRow
  probe : Probe
  digest : ℕ×ZMod p

inductive TrainingState (S : Type) (p : ℕ) where
  | reading (fs : PatternBank S) (rows : List LearnedRow) (top : TopRegisters p)
  | finished (result : LearnedResult p)

def trainingTick {S : Type} {p : ℕ} (install : RowInstaller S) (a : ZMod p) :
    TrainingState S p → ℕ → TrainingState S p
  | .finished v,_ => .finished v
  | .reading fs rows t,x =>
    let z:=trainSweep a fs t.probe t.digest x
    if z.2.2.2 then
      match t.fuel,z.2.1 with
      | f+1,.fixed h u c v =>
        let row : LearnedRow:=⟨t.index,t.width,h,u,c,v⟩
        let fresh:=install row
        .reading (z.1++[fresh.1]) (rows++[row]) ⟨f,t.index+1,t.width*(c+2),.symbol fresh.2,(0,0)⟩
      | _,q => .finished ⟨rows,q,z.2.2.1⟩
    else .reading z.1 rows {t with probe:=z.2.1,digest:=z.2.2.1}

def afterTraining {S : Type} {p : ℕ} : TrainingState S p → LearnedResult p
  | .finished v => v
  | .reading _ rows t => ⟨rows,t.probe,t.digest⟩

def batchTraining {S : Type} {p : ℕ} (install : RowInstaller S) (a : ZMod p) :
    ℕ → ℕ → ℕ → List LearnedRow → Probe → (ℕ×ZMod p) → TrainingEvents → LearnedResult p
  | 0,_,_,rows,q,d,es =>
    let z:=discoverDigest a q d es
    ⟨rows,z.1.1,z.1.2⟩
  | f+1,i,w,rows,q,d,es =>
    let z:=discoverDigest a q d es
    match z.2 with
    | none => ⟨rows,z.1.1,z.1.2⟩
    | some rest =>
      match z.1.1 with
      | .fixed h u c v =>
        let row : LearnedRow:=⟨i,w,h,u,c,v⟩
        let fresh:=install row
        batchTraining install a f (i+1) (w*(c+2)) (rows++[row]) (.symbol fresh.2) (0,0)
          (flatSequence [fresh.1] rest)
      | q => ⟨rows,q,z.1.2⟩

def trainingView {S : Type} {p : ℕ} (install : RowInstaller S) (a : ZMod p)
    (state : TrainingState S p) (tail : TrainingEvents) : LearnedResult p :=
  match state with
  | .finished v => v
  | .reading fs rows t =>
    batchTraining install a t.fuel t.index t.width rows t.probe t.digest (flatSequence fs tail)

def trainingWords (xs : List ℕ) : TrainingEvents :=
  xs.flatMap (fun x=>[.leaf (.one (.sym x)),.done (.raw x)])

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainingPromoteRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks OnlineReport ImplementationProof

def trainingPromoteOps : List Assignment :=
  [⟨.add, 9, 2, 8⟩, ⟨.add, 9, 9, 8⟩, ⟨.mul, 13, 13, 9⟩,
   ⟨.add, 14, 14, 8⟩, ⟨.sub, 15, 15, 8⟩, ⟨.or, 6, 7, 7⟩,
   ⟨.xor, 2, 2, 2⟩, ⟨.xor, 3, 3, 3⟩, ⟨.xor, 4, 4, 4⟩,
   ⟨.xor, 5, 5, 5⟩, ⟨.xor, 10, 10, 10⟩]

end ExactPatternStream.MachineProof
end

/- Stage.PromotionTopReset -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow

def savePromotionTop : List Assignment :=
  [⟨.or,320,2,2⟩,⟨.or,321,13,13⟩,⟨.or,322,14,14⟩,⟨.or,323,15,15⟩,
   ⟨.or,324,16,16⟩,⟨.or,325,17,17⟩,⟨.or,326,32,32⟩]

structure PromotionTopSaved {w : ℕ} (c : Config w) (count width j fuel : ℕ) (res prime deadline : BitVec w) : Prop where
  runCount : c.mem 320=BitVec.ofNat w count
  oldWidth : c.mem 321=BitVec.ofNat w width
  oldIndex : c.mem 322=BitVec.ofNat w j
  oldFuel : c.mem 323=BitVec.ofNat w (fuel+1)
  residual : c.mem 324=res
  modulus : c.mem 325=prime
  deadlineWord : c.mem 326=deadline

def reloadPromotionTop : List Assignment :=
  [⟨.or,2,320,320⟩,⟨.or,7,37,37⟩,⟨.one,8,0,0⟩,⟨.or,13,321,321⟩,
   ⟨.or,14,322,322⟩,⟨.or,15,323,323⟩,⟨.or,16,324,324⟩,⟨.or,17,325,325⟩,⟨.or,32,326,326⟩]
def advancePromotionTop : List Assignment:=reloadPromotionTop++trainingPromoteOps

structure PromotionTopAt {w : ℕ} (c : Config w) (σ m j width fuel : ℕ) (head : Label)
    (res prime deadline : BitVec w) : Prop where
  probe : trainingProbeRep (packedLabelWord w σ m j) c (.symbol head)
  nodeWidth : (c.mem 13).toNat=width
  index : c.mem 14=BitVec.ofNat w j
  fuelWord : c.mem 15=BitVec.ofNat w fuel
  count : c.mem 2=0
  digestLength : c.mem 4=0
  digest : c.mem 5=0
  lock : c.mem 10=0
  unit : c.mem 8=1
  residual : c.mem 16=res
  modulus : c.mem 17=prime
  deadlineWord : c.mem 32=deadline

set_option maxRecDepth 5400
set_option maxHeartbeats 1000000

end ExactPatternStream.ImplementationProof
end

/- Stage.PromotionTrainingAdvance -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow

def savedPromotionPrefix (pre : Program) : Program:=pre++savePromotionTop.map Assignment.instr
def sampledTrainingProgram (pre post : Program) : Program:=
  sampledPromotionProgram (savedPromotionPrefix pre) (advancePromotionTop.map Assignment.instr++post)

set_option maxRecDepth 6800
set_option maxHeartbeats 1600000

attribute [local irreducible] DynBrooks.run
set_option maxRecDepth 6500
set_option maxHeartbeats 1800000

def SampledTrainingAdvanceAt (k cw K : ℕ) : Prop := ∀ {σ pR : ℕ} [NeZero pR]
    (P T : List (Fin σ)) (pre post : Program) (hm : 1≤ P.length) (mn : P.length≤ T.length)
    (twice : T.length≤2*P.length) (hn : 3≤ T.length) (alpha : σ≤ T.length^k),
    let m:=P.length
    let n:=T.length
    let w:=cw*ell n
    let p:=hashPrime (hashB σ m)
    let g:=w/(2*hashQ (hashB σ m))
    let base:=recordsBaseAfterSeeds 512 (68*bigL σ m) g
    ∀ (hf : p≤2^w) (rf : pR≤2^w),
    let one:=FilledDraw.fill (TapeDraw.word (fieldWord p w hf))
    let pair:=one.prod one
    let row:=pair.vector (blockLen σ m)
    let Q:=sampledTrainingProgram pre post
    ∀ (ω : Tape w),ω∈pair.base.ready →
    let seed:=((filledSeedDraw σ m pR w hf rf).run ω).1.1
    let B:=seededBuild P T seed
    ∀ i,let j:=i+1
      let D:=lvl B (j+1)
      j< topIndex B → ∀ (c : Config w) (fuel : ℕ) (x : ZMod pR) (kR : ℕ) (v : Fin j→_) (kRows : ℕ)
        (payload : ℕ→List Bool) (initial : ℕ→ℕ),
      c.pc=pre.length → PromotionSamplingReady P T seed j c payload initial →
      c.mem 13=BitVec.ofNat w (lvl B j).w → c.mem 15=BitVec.ofNat w (fuel+1) →
      c.written⊆trainedParentArena w σ m n B j → c.coinPos=kR+kRows →
      (TapeDraw.word (fieldWord pR w rf)).read ω=some (x,kR) →
      (row.base.vector j).read (afterWords kR ω)=some (v,kRows) →
      ∃ t kNew vNew,let z:=run Q ω c t
        z.pc=pre.length+2788 ∧ PromotionTopAt z σ m (j+1) D.w fuel (patternHead D) (c.mem 16) (c.mem 17) (c.mem 32) ∧
        z.mem 37=packedLabelWord w σ m (j+1) (patternHead D) ∧ z.input=c.input ∧ z.output=c.output ∧ z.coinPos=kR+kNew ∧
        (row.base.vector (j+1)).read (afterWords kR ω)=some (vNew,kNew) ∧
        PausedPromotionSource z g base (promotionPackedState seed B (j+1) g initial) ∧
        (∀ r,(r=75 ∨ 128≤ r) → (r<174 ∨ 192≤ r ∧ r<195 ∨ 213≤ r ∧ r<320 ∨ 327≤ r ∧ r<512) → (r<300 ∨ 316< r) → z.mem r=c.mem r) ∧
        PromotionHeapImage P T seed j z payload ∧
        ∀ u≤ t,(run Q ω c u).written⊆trainedParentArena w σ m n B (j+1) ∧
          (spaceBits w (run Q ω c u):ℝ)≤ K*Real.logb 2 n*Real.logb 2 (Real.logb 2 n)

end ExactPatternStream.ImplementationProof
end

/- Stage.PromotionTrainingLaw -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow MeasureTheory

def PromotionRowCursor {w : ℕ} (σ m pr : ℕ) [NeZero pr] (ω : Tape w) (x : ZMod pr) (height pos : ℕ) : Prop :=
  let p:=hashPrime (hashB σ m)
  ∃ (hf : p≤2^w) (rf : pr≤2^w),
    let one:=FilledDraw.fill (TapeDraw.word (fieldWord p w hf))
    let row:=(one.prod one).vector (blockLen σ m)
    ∃ kR v kRows,(TapeDraw.word (fieldWord pr w rf)).read ω=some (x,kR) ∧
      (row.base.vector height).read (afterWords kR ω)=some (v,kRows) ∧ pos=kR+kRows

attribute [local irreducible] DynBrooks.run
set_option maxRecDepth 6400
set_option maxHeartbeats 1200000

end ExactPatternStream.ImplementationProof
end

/- Stage.FirstPublicParent -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow MeasureTheory

def firstParentCode (e : ℕ) : Program :=
  parentStartOps.map Assignment.instr ++ parentLoopCode (e+9) ++
  parentFieldOps.map Assignment.instr ++ parentPackOps.map Assignment.instr

def firstPublicParentProgram (finish : ℕ) (post : Program) : Program :=
  firstPublicDigestProgram finish (firstParentCode 3180++post)

structure FirstCounterSite (Q : Program) (e : ℕ) : Prop where
  start : ∀ i<9,Q[e+i]?=parentStartOps[i]?.map Assignment.instr
  body : ParentLoopAt Q (e+9)
  fields : ∀ i<11,Q[e+87+i]?=parentFieldOps[i]?.map Assignment.instr
  pack : ∀ i<6,Q[e+98+i]?=parentPackOps[i]?.map Assignment.instr

def FirstPublicParentAt (k cw K : ℕ) : Prop := ∀ {σ : ℕ}
    (P T : List (Fin σ)) (finish : ℕ) (post : Program) (hm : 1≤ P.length),
    P.length≤ T.length → T.length≤2*P.length → 3≤ T.length → σ≤ T.length^k →
    let m:=P.length
    let n:=T.length
    let w:=cw*ell n
    let pr : ℕ:=residualPrime n m σ
    letI : NeZero pr := ⟨(residualPrime n m σ).property.ne_zero⟩
    let g:=w/(2*hashQ (hashB σ m))
    let Q:=firstPublicParentProgram finish post
    let head:=P[0]'hm
    ∃ Φ : (ℕ→BitVec w) → Seeds σ m × ZMod pr,
      (∃ (hf : hashPrime (hashB σ m)≤2^w) (rf : pr≤2^w), Φ=fun ω=>((filledSeedDraw σ m pr w hf rf).run ω).1) ∧
      (∀ E : Set (Seeds σ m × ZMod pr), MeasurableSet (Φ ⁻¹' E) ∧
        coinMeasure w (Φ ⁻¹' E)=ENNReal.ofReal (unifProb (fun s=> s∈E))) ∧
      ∀ᵐ ω ∂coinMeasure w, P≠List.replicate m head →
        let j:=P.findIdx (fun a=> decide (a≠head))
        let B:=seededBuild P T (Φ ω).1
        let u:=(lvl B 0).u
        let v:=(lvl B 0).v
        let r:=seededF (Φ ω).1 0 u v j (rootGroup j u v)
        ∃ c t, streamState Q P T ω j=some c ∧
          let f:=feed c [(streamWords P T).getD j 0]
          let z:=run Q ω f t
          z.pc=3284 ∧ z.input=[] ∧ z.output=[] ∧
          (lvl B 1).P.head?.map ParseTree.label=some (.node r.1 r.2.1 true) ∧ r.2.2=true ∧
          z.mem 37=packedLabelWord w σ m 1 (.node r.1 r.2.1 true) ∧
          (z.mem 41).toNat=(BitVec.ofBoolListBE r.1).toNat ∧ ((z.mem 8).toNat,(z.mem 9).toNat)=r.2.1 ∧
          (z.mem 258).toNat=j ∧ (z.mem 272).toNat=(Φ ω).2.val ∧ (z.mem 273).toNat=pr ∧
          FirstRecordCursor σ m pr ω (Φ ω).2 z.coinPos ∧
          FirstRecordSampler z σ m j g (hashRounds ((j+2)*levelBits σ m 0) (hashB σ m)) ∧
          FirstPromotionStorage P T (Φ ω).1 z ∧
          z.written⊆firstRecordArena σ m n j w g ∧
          (∀ a,post[0]?=some (.read a) → streamState Q P T ω (j+1)=some z) ∧
          ∀ h≤ t,(spaceBits w (run Q ω f h):ℝ) ≤ K*Real.logb 2 n*Real.logb 2 (Real.logb 2 n)

attribute [local irreducible] DynBrooks.run

end ExactPatternStream.ImplementationProof
end

/- Stage.FirstTrainingAdvance -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow

def firstTrainingPrepare : List Assignment :=
  [⟨.one,8,0,0⟩,⟨.or,2,258,258⟩,⟨.or,7,37,37⟩,⟨.one,13,0,0⟩,⟨.xor,14,8,8⟩,
   ⟨.add,15,172,258⟩,⟨.sub,32,15,8⟩,⟨.add,15,15,8⟩,⟨.add,15,15,8⟩,
   ⟨.or,16,272,272⟩,⟨.or,17,273,273⟩]

def firstTrainingReset := firstTrainingPrepare++trainingPromoteOps

structure FirstTrainingTop {w : ℕ} (z : Config w) (σ m group a prime : ℕ) (head : Label) : Prop where
  probe : trainingProbeRep (packedLabelWord w σ m 1) z (.symbol head)
  width : (z.mem 13).toNat=group
  index : (z.mem 14).toNat=1
  fuel : (z.mem 15).toNat=m+1
  count : z.mem 2=0
  digestLength : z.mem 4=0
  digestValue : z.mem 5=0
  lock : z.mem 10=0
  unit : z.mem 8=1
  base : (z.mem 16).toNat=a
  modulus : (z.mem 17).toNat=prime
  deadline : (z.mem 32).toNat=m-1

end ExactPatternStream.ImplementationProof
end

/- Stage.FirstPublicAdvance -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow MeasureTheory

def firstPublicAdvanceProgram (noChange nextPattern trained : ℕ) (post : Program) : Program :=
  firstPublicParentProgram noChange (firstTrainingReset.map Assignment.instr ++ patternPhaseCode nextPattern trained ++ post)

def FirstPublicAdvanceAt (k cw K : ℕ) : Prop := ∀ {σ : ℕ}
    (P T : List (Fin σ)) (noChange nextPattern trained : ℕ) (post : Program) (hm : 1≤ P.length),
    P.length≤ T.length → T.length≤2*P.length → 3≤ T.length → σ≤ T.length^k →
    let m:=P.length
    let n:=T.length
    let w:=cw*ell n
    let pr : ℕ:=residualPrime n m σ
    letI : NeZero pr := ⟨(residualPrime n m σ).property.ne_zero⟩
    let g:=w/(2*hashQ (hashB σ m))
    let Q:=firstPublicAdvanceProgram noChange nextPattern trained post
    let head:=P[0]'hm
    ∃ Φ : (ℕ→BitVec w) → Seeds σ m × ZMod pr,
      (∃ (hf : hashPrime (hashB σ m)≤2^w) (rf : pr≤2^w), Φ=fun ω=>((filledSeedDraw σ m pr w hf rf).run ω).1) ∧
      (∀ E : Set (Seeds σ m × ZMod pr),MeasurableSet (Φ ⁻¹' E) ∧
        coinMeasure w (Φ ⁻¹' E)=ENNReal.ofReal (unifProb (fun s=> s∈E))) ∧
      ∀ᵐ ω ∂coinMeasure w,P≠List.replicate m head →
        let j:=P.findIdx (fun a=> decide (a≠head))
        let B:=seededBuild P T (Φ ω).1
        let L:=lvl B 1
        ∃ c t,streamState Q P T ω j=some c ∧
          let f:=feed c [(streamWords P T).getD j 0]
          let z:=run Q ω f t
          z.pc=(if j+1=m then trained else nextPattern) ∧ z.input=[] ∧ z.output=[] ∧
          FirstTrainingTop z σ m L.w (Φ ω).2.val pr (patternHead L) ∧
          z.mem 37=packedLabelWord w σ m 1 (patternHead L) ∧
          (z.mem 258).toNat=j ∧ (z.mem 272).toNat=(Φ ω).2.val ∧ (z.mem 273).toNat=pr ∧
          FirstRecordCursor σ m pr ω (Φ ω).2 z.coinPos ∧
          FirstRecordSampler z σ m (j+1) g (hashRounds ((j+2)*levelBits σ m 0) (hashB σ m)) ∧
          FirstPromotionStorage P T (Φ ω).1 z ∧
          z.written⊆firstRecordArena σ m n j w g ∧
          (∀ a,Q[z.pc]?=some (.read a) → streamState Q P T ω (j+1)=some z) ∧
          ∀ h≤ t,(spaceBits w (run Q ω f h):ℝ)≤ K*Real.logb 2 n*Real.logb 2 (Real.logb 2 n)

attribute [local irreducible] DynBrooks.run

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassLayout -/
section
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof

def lockCountArgs : List Assignment := [⟨.or,334,0,0⟩,⟨.or,12,2,2⟩]

def lockRecordArgs : List Assignment :=
  [⟨.one,8,0,0⟩, ⟨.or,0,334,334⟩, ⟨.or,20,327,327⟩, ⟨.or,21,328,328⟩,
   ⟨.or,23,330,330⟩, ⟨.or,24,10,10⟩,
   ⟨.add,332,10,10⟩, ⟨.add,22,329,332⟩, ⟨.add,22,22,8⟩,
   ⟨.add,332,332,10⟩,
   ⟨.add,335,8,8⟩, ⟨.mul,336,335,335⟩, ⟨.mul,26,336,336⟩,
   ⟨.add,26,26,8⟩, ⟨.add,336,336,8⟩, ⟨.mul,26,26,336⟩,
   ⟨.mul,26,26,335⟩, ⟨.mul,26,26,141⟩, ⟨.mul,26,26,332⟩,
   ⟨.add,329,22,26⟩, ⟨.add,329,329,26⟩,
   ⟨.add,329,329,23⟩, ⟨.add,329,329,23⟩, ⟨.add,329,329,332⟩,
   ⟨.add,333,10,8⟩, ⟨.mul,333,333,331⟩, ⟨.add,329,329,333⟩,
   ⟨.add,335,335,8⟩, ⟨.add,335,335,335⟩, ⟨.add,329,329,335⟩]

def lockAllocatorCode (entry : ℕ) : Program :=
  lockCountArgs.map Assignment.instr ++ saveHeaderArgs.map Assignment.instr ++
  (clogCode.take 9).map (offsetInstr (entry+8)) ++ restoreHeaderArgs.map Assignment.instr ++
  lockRecordArgs.map Assignment.instr

structure LockAllocatorAt (Q : Program) (entry : ℕ) : Prop where
  args : ∀ i<2,Q[entry+i]?=lockCountArgs[i]?.map Assignment.instr
  save : ∀ i< saveHeaderArgs.length,Q[entry+2+i]?=saveHeaderArgs[i]?.map Assignment.instr
  log : AtBoundary Q clogCode (entry+2+6) 9
  restore : ∀ i< restoreHeaderArgs.length,Q[entry+2+15+i]?=restoreHeaderArgs[i]?.map Assignment.instr
  record : ∀ i<30,Q[entry+21+i]?=lockRecordArgs[i]?.map Assignment.instr

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassProgram -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport HashProof SeedRow MeasureTheory

def lockCallbackPrefix (pre : Program) (stay : ℕ) : Program :=
  pre++trainingDoneOps.map Assignment.instr++trainingLockCode stay (pre.length+19)

def lockSamplerPrefix (pre : Program) (stay : ℕ) : Program :=
  lockCallbackPrefix pre stay++lockAllocatorCode (pre.length+19)

def patternPromotionProgram (pre post : Program) (stay : ℕ) : Program :=
  sampledTrainingProgram (lockSamplerPrefix pre stay) post

end ExactPatternStream.ImplementationProof
end

/- Stage.OnlineReportReplay -/
section
namespace ExactPatternStream.OnlineReport
open ImplementationProof

variable {Item δ β : Type*}

def resumeAfter (u v marker : Label) (c : ℕ) (item : Item) (first : Bool)
    (init : δ) (step : δ → Label → δ) (finish : δ → β)
    (seen : List Label) (rest : List (LevelEvent Item Label)) :=
  let q:=triggerStart c first; let r:=padResidue c (-1)
  let st:=seen.foldl (padNext u v c) (q,r)
  let replay:=padForward u v marker c item q r (seen.map LevelEvent.done)
  let gs:=(groupLabels c (init,false) (groupBitStep step) (fun d => (finish d.1,d.2))
    (c+1) (init,false) (replay.filterMap LevelEvent.done?)).2
  let tail:=padForward u v marker c item st.1 st.2 rest
  groupFeed c (init,false) (groupBitStep step) (fun d => (finish d.1,d.2)) gs.1 gs.2 tail

end ExactPatternStream.OnlineReport
end

/- Stage.OnlineTraceExpand -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream.CompletenessProof ExactPatternStream.SoundProof

variable {L α β : Type*}

def unmark (n : TraceNode L (Label×Bool)) : TraceNode L Label := (n.1,n.2.1)

end ExactPatternStream.ImplementationProof
end

/- Stage.OnlineBuildLevel -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream.CompletenessProof ExactPatternStream.SoundProof

def parentLabel (F : GroupHash) (i : ℕ) (u v : Label) (c : ℕ) (X : List Label) : Label :=
  let z := F i u v c X
  .node z.1 z.2.1 z.2.2

end ExactPatternStream.ImplementationProof
end

/- Stage.OnlineTreeTrace -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream.CompletenessProof

variable {L α β δ : Type*}

def LevelEvent.mapDone (f : α→β) : LevelEvent L α → LevelEvent L β
  | .leaf x => .leaf x
  | .done a => .done (f a)

def frameOf (items : ParseTree → List L) (t : ParseTree) : TraceNode L Label := (items t,t.label)

end ExactPatternStream.ImplementationProof
end

/- Stage.GroupReader -/
section
namespace ExactPatternStream.GroupReader
open ExactPatternStream

def onCodes {I A B C : Type} (e : Evaluator I A B) (code : C → List A) : Evaluator I C B :=
  ⟨e.bits,e.init,fun q x => (code x).foldl e.step q,e.out⟩

theorem onCodes_run {I A B C : Type} (e : Evaluator I A B) (code : C → List A)
    (s : I) (xs : List C) : (onCodes e code).run s xs=e.run s (xs.flatMap code) := by
  have fold (q : Fin e.bits → Bool) : xs.foldl (fun q x => (code x).foldl e.step q) q =
      (xs.flatMap code).foldl e.step q := by
    induction xs generalizing q with
    | nil => rfl
    | cons a xs ih => simp only [List.foldl_cons,List.flatMap_cons,List.foldl_append]; exact ih _
  exact congrArg e.out (fold _)

def both {I J A B C : Type} (e : Evaluator I A B) (f : Evaluator J A C) :
    Evaluator (I×J) A (B×C) where
  bits := e.bits+f.bits
  init s := Fin.append (e.init s.1) (f.init s.2)
  step q x := Fin.append (e.step (q ∘ Fin.castAdd f.bits) x) (f.step (q ∘ Fin.natAdd e.bits) x)
  out q := (e.out (q ∘ Fin.castAdd f.bits), f.out (q ∘ Fin.natAdd e.bits))

theorem both_run {I J A B C : Type} (e : Evaluator I A B) (f : Evaluator J A C)
    (i : I) (j : J) (xs : List A) : (both e f).run (i,j) xs=(e.run i xs,f.run j xs) := by
  have fold (a : Fin e.bits → Bool) (b : Fin f.bits → Bool) :
      xs.foldl (both e f).step (Fin.append a b)=Fin.append (xs.foldl e.step a) (xs.foldl f.step b) := by
    induction xs generalizing a b with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.foldl_cons]
      convert ih (e.step a x) (f.step b x) using 1 <;> simp [both,Function.comp_def]
  change (both e f).out (xs.foldl (both e f).step (Fin.append (e.init i) (f.init j)))=_
  rw [fold]
  simp [both,Evaluator.run,Function.comp_def]

abbrev AlphaState := Option (Bool × Bool)

def alphaRead (i : ℕ) (u v : Label) (q : AlphaState) (x : Label) : AlphaState :=
  match q with
  | none => some (alphaOf x, false)
  | some (ok,_) => some (ok && decide (x=u), decide (x=Label.marker i) || (ok && decide (x=v)))

def alphaOut (q : AlphaState) := (q.getD (false,false)).2

theorem lemma92GroupReader_alpha_fold (i : ℕ) (u v : Label) (ok old : Bool) (xs : List Label) :
    ((xs.foldl (alphaRead i u v) (some (ok,old))).getD (false,false)).1 =
      (ok && xs.all (fun x => decide (x=u))) := by
  induction xs generalizing ok old with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons,alphaRead,ih,List.all_cons,Bool.and_assoc]

theorem lemma92GroupReader_alpha_present (i : ℕ) (u v : Label) (ok old : Bool) (xs : List Label) :
    (xs.foldl (alphaRead i u v) (some (ok,old))).isSome := by
  induction xs generalizing ok old with
  | nil => rfl
  | cons x xs ih => exact ih _ _

theorem alpha_stream (i : ℕ) (u v : Label) (c : ℕ) (xs : List Label)
    (hl : xs.length=c+2) :
    alphaOut (xs.foldl (alphaRead i u v) none)=alphaGroup i u v c xs := by
  cases xs with
  | nil => simp at hl
  | cons a ys =>
    have hne : ys≠[] := by rintro rfl; simp at hl
    obtain ⟨mid,last,rfl⟩ : ∃ (mid : List Label) (last : Label),ys=mid++[last] := ⟨_,_,(List.dropLast_append_getLast hne).symm⟩
    have len : mid.length=c := by simp at hl; omega
    have h := lemma92GroupReader_alpha_fold i u v (alphaOf a) false mid
    have ne := lemma92GroupReader_alpha_present i u v (alphaOf a) false mid
    cases hq : mid.foldl (alphaRead i u v) (some (alphaOf a,false)) with
    | none => simp [hq] at ne
    | some q =>
      have rep : mid=List.replicate c u ↔ ∀ x∈mid,x=u := by
        rw [List.eq_replicate_iff]; simp [len]
      simp only [hq,Option.getD_some] at h
      have lastEq : (a::(mid++[last])).getD (c+1) default=last := by
        simp [List.getD_eq_getElem?_getD,←len]
      have tailEq : mid++[last]=List.replicate c u ++ [v] ↔ mid=List.replicate c u ∧ last=v := by
        constructor
        · intro he
          obtain ⟨h₁,h₂⟩ := List.append_inj he (by simpa using len)
          exact ⟨h₁,by simpa using h₂⟩
        · rintro ⟨rfl,rfl⟩; rfl
      have allEq : mid.all (fun x => decide (x=u)) = decide (mid=List.replicate c u) := by
        apply Bool.eq_iff_iff.mpr; simp [rep]
      cases q with
      | mk good old =>
        simp only [List.foldl_cons,List.foldl_append,List.foldl_nil,alphaRead,hq,alphaOut,
          Option.getD_some,alphaGroup,lastEq,List.drop_succ_cons,List.drop_zero,List.getD_cons_zero,
          tailEq] at *
        rw [h,allEq]
        by_cases h₁ : last=v <;> by_cases h₂ : mid=List.replicate c u <;>
          simp [h₁,h₂,Bool.and_comm]

theorem alpha_evaluator (i : ℕ) (u v : Label) (c : ℕ) :
    ∃ e : Evaluator Unit Label Bool, e.bits=3 ∧
      ∀ xs : List Label, xs.length=c+2 → e.run () xs=alphaGroup i u v c xs := by
  obtain ⟨ev,he,hr⟩ := CounterProof.evaluator_of_states (none : AlphaState) (alphaRead i u v)
    alphaOut 3 (by decide)
  exact ⟨ev,he,fun xs h => (hr _).trans (alpha_stream i u v c xs h)⟩

end ExactPatternStream.GroupReader
end

/- Stage.GroupParentReader -/
section
namespace ExactPatternStream.GroupReader
open ExactPatternStream

theorem parent_evaluator {σ m : ℕ} (i c N : ℕ) (u v : Label) :
    let g := c+2
    let L := g*levelBits σ m i
    let b := hashB σ m
    let k := kCnt σ m
    ∃ e : Evaluator (HSeed L b) Label (List Bool × (ℕ×ℕ) × Bool),
      (e.bits:ℝ) ≤ 170*b*Real.logb 2 (2+(L:ℝ)/b) +
          ((Nat.clog 2 g+1)*CounterProof.slotBits k N+3 : ℕ) ∧
      ∀ (s : Seeds σ m) (xs : List Label), xs.length=g →
        (∀ x∈xs, SoundProof.Coded σ m i x) →
        (∀ x∈xs, IsCounter k (cntOf σ m x)) →
        ((xs.map (cntOf σ m)).map val).sum ≤ N →
        e.run (levelSeed s i L) xs = seededF s i u v c xs := by
  intro g L b k
  obtain ⟨_,hash,hhash,hash_ok⟩ := HashProof.seed_and_evaluator L b
  obtain ⟨cnt,hcnt,cnt_ok⟩ := CounterProof.counter_reader k g N
  obtain ⟨act,hact,act_ok⟩ := alpha_evaluator i u v c
  let h := onCodes hash (codeLabel σ m i)
  let z := onCodes cnt (fun x => [cntOf σ m x])
  let combined := both h (both z act)
  let e : Evaluator (HSeed L b) Label (List Bool × (ℕ×ℕ) × Bool) :=
    ⟨combined.bits,fun s => combined.init (s,(),()),combined.step,combined.out⟩
  refine ⟨e,?_,?_⟩
  · change ((hash.bits+(cnt.bits+act.bits):ℕ):ℝ)≤ _
    rw [hcnt,hact,Nat.cast_add]
    exact add_le_add hhash le_rfl
  · intro s xs hl codes cs cap
    have len : (keyOf σ m i xs).length=L :=
      (SoundProof.key_width xs codes).trans (by rw [hl])
    change combined.run (levelSeed s i L,(),()) xs=_
    rw [both_run,both_run,onCodes_run,onCodes_run]
    simp only [←List.map_eq_flatMap] 
    exact Prod.ext (hash_ok _ _ len) (Prod.ext (cnt_ok _ (by simpa) (by simpa using cs) cap)
      (act_ok _ hl))

end ExactPatternStream.GroupReader
end

/- Stage.CanonicalGroupReader -/
section
namespace ExactPatternStream.ImplementationProof

noncomputable def canonicalParent (σ m i c n : ℕ) (u v : Label) :
    Evaluator (HSeed ((c+2)*levelBits σ m i) (hashB σ m)) Label (List Bool × (ℕ×ℕ) × Bool) :=
  Classical.choose (GroupReader.parent_evaluator (σ:=σ) (m:=m) i c n u v)

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPass -/
section
namespace ExactPatternStream.ImplementationProof

structure PatternView where
  i : ℕ
  w : ℕ
  c : ℕ
  u : Label
  v : Label
  nodes : List ParseTree
  annotations : List Bool
  residuals : List ParseTree

def patternView (L : Level) : PatternView :=
  ⟨L.i,L.w,L.c,L.u,L.v,L.P,L.AP,L.stackP⟩

structure FrozenLevel (p : ℕ) where
  index : ℕ
  width : ℕ
  count : ℕ
  triggerU : Label
  triggerV : Label
  runLabel : Label
  residual : ℕ × ZMod p

def freezeLevel {p : ℕ} (a : ZMod p) (L : Level) : FrozenLevel p :=
  ⟨L.i,L.w,L.c,L.u,L.v,(labels L.P).getD 1 default,fR a L.Res⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.OnlineCascade -/
section
namespace ExactPatternStream.ImplementationProof
open SoundProof CompletenessProof OnlineReport

abbrev TextEvent := LevelEvent LeafItem Label

structure TextLayer where
  i : ℕ
  w : ℕ
  c : ℕ
  u : Label
  v : Label

def textLayer (L : Level) : TextLayer := ⟨L.i,L.w,L.c,L.u,L.v⟩

noncomputable def textStep {σ m : ℕ} (n : ℕ) (s : Seeds σ m) (j : ℕ) (d : TextLayer)
    (es : List TextEvent) : List TextEvent := by
  classical
  exact ((runLevel d.u d.v (.marker d.i) d.c (.padding d.w : LeafItem) (decide (j=0))
    ((canonicalParent σ m d.i d.c n d.u d.v).init
      (levelSeed s d.i ((d.c+2)*levelBits σ m d.i)))
    (canonicalParent σ m d.i d.c n d.u d.v).step
    (fun q => let z := (canonicalParent σ m d.i d.c n d.u d.v).out q
              Label.node z.1 z.2.1 z.2.2) es).1).map (LevelEvent.mapDone Prod.fst)

def rawEvents {σ : ℕ} (T : List (Fin σ)) : List TextEvent :=
  T.flatMap fun a => [.leaf (.one (.sym a.val)),.done (.raw a.val)]

noncomputable def textCascade {σ : ℕ} (P : List (Fin σ)) (s : Seeds σ P.length) (n : ℕ)
    (input : List TextEvent) : ℕ → List TextEvent
  | 0 => input
  | j+1 => textStep n s j (textLayer (lvl (seededBuild P [] s) j)) (textCascade P s n input j)

def textTrace (L : Level) : List TextEvent :=
  levelTrace (L.T.map fun t => (nodeItems t,t.label)) (L.stackT.flatMap nodeItems)

end ExactPatternStream.ImplementationProof
end

/- Stage.OnlinePatternLearner -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport

structure LearnedPattern (p : ℕ) where
  layers : List TextLayer
  symbol : Label
  count : ℕ
  residual : ℕ × ZMod p

def stoppedRun : Probe → Label × ℕ
  | .counting _ u c => (u,c)
  | _ => (default,0)

noncomputable def promotePattern {σ m : ℕ} (ω : Seeds σ m) (n i w c : ℕ) (head u v : Label)
    (rest : List TextEvent) : Label × List TextEvent :=
  let e:=canonicalParent σ m i c n u v
  let init:=e.init (levelSeed ω i ((c+2)*levelBits σ m i))
  let finish (st : Fin e.bits→Bool):=let z:=e.out st; Label.node z.1 z.2.1 z.2.2
  let seen:=([head]++List.replicate c u)++[v]
  let replay:=(runLevel u v (.marker i) c (.padding w : LeafItem) false init e.step finish
    (seen.map LevelEvent.done)).1.filterMap LevelEvent.done?
  let next:=(resumeAfter u v (.marker i) c (.padding w) false init e.step finish seen rest).1.map
    (LevelEvent.mapDone Prod.fst)
  ((replay.head?.map Prod.fst).getD default,next)

noncomputable def learnPatternFrom {σ m p : ℕ} (ω : Seeds σ m) (a : ZMod p) (n : ℕ) :
    ℕ → ℕ → ℕ → Label → List TextEvent → LearnedPattern p
  | fuel, i, w, head, es =>
    let result:=discoverDigest a (.symbol head) (0,0) es
    match fuel,result.1.1,result.2 with
    | fuel+1,.fixed hd u c v,some rest =>
      let layer : TextLayer:=⟨i,w,c,u,v⟩
      let promoted:=promotePattern ω n i w c hd u v rest
      let next:=learnPatternFrom ω a n fuel (i+1) (w*(c+2)) promoted.1 promoted.2
      {next with layers:=layer::next.layers}
    | _,q,_ => ⟨[],(stoppedRun q).1,(stoppedRun q).2,result.1.2⟩

noncomputable def learnPattern {σ m p : ℕ} (ω : Seeds σ m) (a : ZMod p) (n : ℕ)
    (es : List TextEvent) := learnPatternFrom ω a n (m+2) 0 1 (.guard) es

end ExactPatternStream.ImplementationProof
end

/- Stage.OnlinePatternPromotion -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport SoundProof CompletenessProof

def lemma92OnlinePatternPromotion_pf (t : ParseTree) : TraceNode LeafItem Label := (nodeItems t,t.label)

def unreadAfter (L : Level) := levelTrace ((L.P.map lemma92OnlinePatternPromotion_pf).drop L.g) (L.stackP.flatMap nodeItems)

end ExactPatternStream.ImplementationProof
end

/- Stage.OnlinePatternCorrect -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport CompletenessProof SoundProof

def learnedView {p : ℕ} (a : ZMod p) (B : List Level) (j : ℕ) : LearnedPattern p :=
  let h:=topIndex B; let L:=lvl B h
  ⟨(List.range' j (h-j)).map (fun i=> textLayer (lvl B i)),terminalSymbol L,L.c,fR a L.Res⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.TerminalLabelWord -/
section
namespace ExactPatternStream.MachineProof
open SoundProof

def terminalFallbackWord (w σ m i : ℕ) : BitVec w :=
  if i=0 then 0 else BitVec.ofNat w (2^levelBits σ m i)

end ExactPatternStream.MachineProof
end

/- Stage.TerminalProbeDomain -/
section
namespace ExactPatternStream.MachineProof
open CompletenessProof SoundProof OnlineReport

def terminalProbeWord (w σ m h : ℕ) (L : Level) :=
  if L.c=0 then (if h=0 then 0 else BitVec.allOnes w) else packedLabelWord w σ m h (terminalSymbol L)

end ExactPatternStream.MachineProof
end

/- Stage.TrainingProbeArrival -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks SoundProof OnlineReport ImplementationProof

def lemma92TrainingProbeArrival_codedRun (σ m i : ℕ) : Probe → Prop
  | .counting _ u _ => Coded σ m i u
  | _ => True

end ExactPatternStream.MachineProof
end

/- Stage.RegisterPlacement -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

def placeInstr (ρ : Equiv.Perm ℕ) : Instr → Instr
  | .one i => .one (ρ i)
  | .add i j k => .add (ρ i) (ρ j) (ρ k)
  | .sub i j k => .sub (ρ i) (ρ j) (ρ k)
  | .mul i j k => .mul (ρ i) (ρ j) (ρ k)
  | .udiv i j k => .udiv (ρ i) (ρ j) (ρ k)
  | .umod i j k => .umod (ρ i) (ρ j) (ρ k)
  | .band i j k => .band (ρ i) (ρ j) (ρ k)
  | .bor i j k => .bor (ρ i) (ρ j) (ρ k)
  | .bxor i j k => .bxor (ρ i) (ρ j) (ρ k)
  | .shl i j k => .shl (ρ i) (ρ j) (ρ k)
  | .shr i j k => .shr (ρ i) (ρ j) (ρ k)
  | .load i j => .load (ρ i) (ρ j)
  | .store i j => .store (ρ i) (ρ j)
  | .bltz i l => .bltz (ρ i) l
  | .jmp l => .jmp l
  | .read i => .read (ρ i)
  | .write i => .write (ρ i)
  | .coin i => .coin (ρ i)
  | .halt => .halt

def placeConfig {w : ℕ} (ρ : Equiv.Perm ℕ) (c : Config w) : Config w :=
  {c with mem:=fun a => c.mem (ρ.symm a),written:=c.written.image ρ}

def FixedPointers {w : ℕ} (ρ : Equiv.Perm ℕ) (c : Config w) : Option Instr → Prop
  | some (.load _ j) => ρ (c.mem j).toNat=(c.mem j).toNat
  | some (.store i _) => ρ (c.mem i).toNat=(c.mem i).toNat
  | _ => True

end ExactPatternStream.MachineProof
end

/- Stage.PaddingInlineRAM -/
section
namespace ExactPatternStream.OnlineReport
open DynBrooks MachineProof

def lemma92PaddingInlineRAM_padScratch : Finset ℕ := {4,5,6,7,8,10}

def reporterPaddingRegisters : Equiv.Perm ℕ :=
  (Equiv.swap 1 26).trans ((Equiv.swap 3 27).trans ((Equiv.swap 4 18).trans
    ((Equiv.swap 5 29).trans ((Equiv.swap 6 30).trans ((Equiv.swap 7 31).trans
      ((Equiv.swap 8 17).trans ((Equiv.swap 9 19).trans (Equiv.swap 10 35))))))))

def relocatedPaddingKernel (ρ : Equiv.Perm ℕ) : Program := padFingerprintCode.map (placeInstr ρ)

def relocatedPaddingCells (ρ : Equiv.Perm ℕ) : Finset ℕ := lemma92PaddingInlineRAM_padScratch.image ρ

def reporterPaddingKernel : Program := relocatedPaddingKernel reporterPaddingRegisters

def reporterPaddingCells : Finset ℕ := relocatedPaddingCells reporterPaddingRegisters

end ExactPatternStream.OnlineReport
end

/- Stage.TrainingPaddingABI -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

def trainingPaddingPlace : Equiv.Perm ℕ :=
  (Equiv.swap 8 4).trans ((Equiv.swap 8 5).trans ((Equiv.swap 8 19).trans
    ((Equiv.swap 1 16).trans ((Equiv.swap 3 17).trans ((Equiv.swap 6 20).trans
      ((Equiv.swap 7 21).trans ((Equiv.swap 9 22).trans (Equiv.swap 10 23))))))))

def trainingPaddingCapInstruction : Instr := .add 22 4 19

end ExactPatternStream.MachineProof
end

/- Stage.TrainingPaddingInline -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks OnlineReport

def trainingPaddingKernel : Program := relocatedPaddingKernel trainingPaddingPlace

def trainingPaddingCells : Finset ℕ := insert 22 (relocatedPaddingCells trainingPaddingPlace)

end ExactPatternStream.MachineProof
end

/- Stage.TrainingSinkRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks OnlineReport ImplementationProof

structure TrainingSinkRep {w p : ℕ} (enc : Label → BitVec w) (q : ProbeAcc p) (c : Config w) : Prop where
  probe : trainingProbeRep enc c q.1
  digestLength : (c.mem 4).toNat = q.2.1.1
  digestValue : (c.mem 5).toNat = q.2.1.2.val
  locked : c.mem 10 = bitWord w q.2.2

end ExactPatternStream.MachineProof
end

/- Stage.TrainingTerminalSink -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks OnlineReport SoundProof ImplementationProof

def trainingStageTrace (B : List Level) (j : ℕ) :=
  let L := lvl B j
  let events := patternTail L
  if j=topIndex B then events else events.take (events.length-(unreadAfter L).length)

end ExactPatternStream.MachineProof
end

/- Stage.PatternPassPromotion -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport HashProof SeedRow

structure PatternPassStorage {σ w : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length) (j : ℕ)
    (c : Config w) (payload : ℕ→List Bool) (initial : ℕ→ℕ) : Prop where
  word : (c.mem 327).toNat=w
  base : (c.mem 328).toNat=recordsBaseAfterSeeds 512 (68*bigL σ P.length) (w/(2*hashQ (hashB σ P.length)))
  firstFree : (c.mem 329).toNat=trainedHeapBits σ P.length T.length (seededBuild P T seed) j
  label : (c.mem 330).toNat=levelBits σ P.length j
  slot : (c.mem 331).toNat=slotBits (kCnt σ P.length) T.length
  level : (c.mem 14).toNat=j
  alphabet : (c.mem 171).toNat=σ
  hash : (c.mem 141).toNat=hashB σ P.length
  size : (c.mem 75).toNat=Nat.clog 2 (P.length+σ)
  prime : (c.mem 192).toNat=hashPrime (hashB σ P.length)
  block : (c.mem 193).toNat=blockLen σ P.length
  pack : (c.mem 194).toNat=w/(2*hashQ (hashB σ P.length))
  rootBits : c.mem 337=BitVec.ofNat w (levelBits σ P.length 0)
  precision : c.mem 338=BitVec.ofNat w (kCnt σ P.length)
  rootTerm : c.mem 339=BitVec.ofNat w (bigL σ P.length)
  lengths : ∀ a< j,(payload a).length=countPayloadBits σ P.length T.length a (trainedCounts (seededBuild P T seed) a)
  image : HeaderImage c (c.mem 328).toNat 0 (countRecordHeap j (trainedCounts (seededBuild P T seed)) payload)
  fresh : ∀ a,(c.mem 329).toNat≤ a → readBit c.mem (c.mem 328).toNat a=false
  sampler : PausedPromotionSource c (c.mem 194).toNat (c.mem 328).toNat
    (promotionPackedState seed (seededBuild P T seed) j (c.mem 194).toNat initial)

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassAdvance -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport HashProof SeedRow MeasureTheory

attribute [local irreducible] DynBrooks.run
set_option maxRecDepth 6500
set_option maxHeartbeats 1700000

def PatternPassAdvanceAt (k cw K : ℕ) : Prop := ∀ {σ : ℕ} (P T : List (Fin σ))
    (pre post : Program) (stay : ℕ),1≤ P.length → P.length≤ T.length → T.length≤2*P.length → 3≤ T.length →
    σ≤ T.length^k →
    let m:=P.length
    let n:=T.length
    let w:=cw*ell n
    let pr : ℕ:=residualPrime n m σ
    letI : NeZero pr:=⟨(residualPrime n m σ).property.ne_zero⟩
    let Q:=patternPromotionProgram pre post stay
    ∃ (hf : hashPrime (hashB σ m)≤2^w) (rf : pr≤2^w),
      let Φ:=fun ω=>((filledSeedDraw σ m pr w hf rf).run ω).1
    
      (∀ E : Set (Seeds σ m×ZMod pr),MeasurableSet (Φ ⁻¹' E) ∧
        coinMeasure w (Φ ⁻¹' E)=ENNReal.ofReal (unifProb (fun z=> z∈E))) ∧
      ∀ᵐ ω ∂coinMeasure w,let seed:=(Φ ω).1
        let B:=seededBuild P T seed
        ∀ i,let j:=i+1
          let L:=lvl B j
          let D:=lvl B (j+1)
          j< topIndex B → ∀ (c : Config w) (fuel : ℕ) (payload : ℕ→List Bool) (initial : ℕ→ℕ),
          c.pc=pre.length → PatternPassStorage P T seed j c payload initial →
          c.mem 13=BitVec.ofNat w L.w → c.mem 15=BitVec.ofNat w (fuel+1) →
          c.written⊆trainedParentArena w σ m n B j → PromotionRowCursor σ m pr ω (Φ ω).2 j c.coinPos →
          ∃ before incoming,trainingStageTrace B j=before++[.done incoming] ∧
          (c.mem 0=packedLabelWord w σ m j incoming → c.mem 8=1 →
          trainingProbeRep (packedLabelWord w σ m j) c ((before.filterMap LevelEvent.done?).foldl probeRead (.symbol (patternHead L))) →
          ∃ t,let z:=run Q ω c t
            z.pc=pre.length+2858 ∧ PromotionTopAt z σ m (j+1) D.w fuel (patternHead D) (c.mem 16) (c.mem 17) (c.mem 32) ∧
            z.mem 37=packedLabelWord w σ m (j+1) (patternHead D) ∧ z.input=c.input ∧ z.output=c.output ∧
            PromotionRowCursor σ m pr ω (Φ ω).2 (j+1) z.coinPos ∧
            (∃ row,PatternPassStorage P T seed (j+1) z (Function.update payload j row) initial ∧
              ∀ u< row.length, u< countHashBits σ m j L.c ∨ 2*countHashBits σ m j L.c≤ u →
                row[u]?.getD false=(promotionInitialRow (w:=w) P T seed j)[u]?.getD false) ∧
            z.mem 170=c.mem 170 ∧ z.mem 172=c.mem 172 ∧
            ∀ u≤ t,(run Q ω c u).written⊆trainedParentArena w σ m n B (j+1) ∧
              (spaceBits w (run Q ω c u):ℝ)≤ K*Real.logb 2 n*Real.logb 2 (Real.logb 2 n))

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternEpoch -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

structure PatternEpochEntry {w : ℕ} (c : Config w) (base remaining : ℕ) : Prop where
  pc : c.pc = base
  empty : c.input = []
  silent : c.output = []
  unit : (c.mem 8).toNat = 1
  count : (c.mem 172).toNat = remaining

end ExactPatternStream.MachineProof
end

/- Stage.PatternPassBootstrap -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SeedRow

def bootstrapStartOps : List Assignment :=
  [⟨.or,349,172,172⟩, ⟨.one,8,0,0⟩, ⟨.add,172,32,8⟩]

def bootstrapParamOps : List Assignment :=
  [⟨.or,327,1,1⟩,⟨.one,8,0,0⟩,⟨.or,337,14,14⟩,⟨.add,338,9,8⟩,⟨.add,338,338,8⟩,
   ⟨.add,141,9,9⟩,⟨.add,141,141,141⟩,⟨.add,141,141,141⟩,⟨.add,141,141,141⟩,
   ⟨.add,330,338,10⟩,⟨.add,330,330,8⟩,⟨.add,330,330,141⟩,⟨.add,330,330,8⟩,⟨.add,330,330,8⟩]

def bootstrapBaseOps : List Assignment :=
  [⟨.or,75,12,12⟩,⟨.add,339,12,12⟩,⟨.add,339,339,339⟩,⟨.add,339,339,339⟩,
   ⟨.one,8,0,0⟩,⟨.add,332,8,8⟩,⟨.mul,333,332,332⟩,⟨.mul,334,333,333⟩,
   ⟨.mul,335,334,333⟩,⟨.add,335,335,333⟩,⟨.mul,335,335,339⟩,⟨.div,328,335,194⟩,
   ⟨.mul,335,334,334⟩,⟨.add,335,335,335⟩,⟨.add,328,328,335⟩,⟨.add,328,328,8⟩]

def bootstrapTextLength : List Assignment := [⟨.add,0,170,8⟩]
def bootstrapExponent : List Assignment := [⟨.or,0,12,12⟩]
def bootstrapCount : List Assignment := [⟨.add,0,258,8⟩,⟨.add,0,0,8⟩]
def bootstrapSlotOps : List Assignment := [⟨.add,331,338,12⟩,⟨.add,331,331,8⟩,⟨.add,331,331,8⟩]

def bootstrapRootOps : List Assignment :=
  [⟨.add,332,12,12⟩,⟨.add,329,332,8⟩,⟨.add,332,332,12⟩,⟨.add,340,332,339⟩,
   ⟨.add,335,8,8⟩,⟨.mul,336,335,335⟩,⟨.mul,341,336,336⟩,⟨.add,341,341,8⟩,
   ⟨.add,336,336,8⟩,⟨.mul,341,341,336⟩,⟨.mul,341,341,335⟩,⟨.mul,341,341,141⟩,⟨.mul,341,341,340⟩,
   ⟨.add,329,329,341⟩,⟨.add,329,329,341⟩,⟨.add,329,329,337⟩,⟨.add,329,329,337⟩,⟨.add,329,329,332⟩,
   ⟨.add,333,12,8⟩,⟨.mul,333,333,331⟩,⟨.add,329,329,333⟩,⟨.add,335,335,8⟩,⟨.add,335,335,335⟩,
   ⟨.add,329,329,335⟩,⟨.or,172,349,349⟩]

def patternBootstrapCode (e : ℕ) : Program :=
  (copyBank 0 350 18).map Assignment.instr ++ bootstrapStartOps.map Assignment.instr ++
  parameterLogsCode (e+21) ++ bootstrapParamOps.map Assignment.instr ++
  parameterLogCode (e+92) parameterSumOps 12 ++ bootstrapBaseOps.map Assignment.instr ++
  parameterLogCode (e+119) bootstrapTextLength 12 ++ parameterLogCode (e+130) bootstrapExponent 12 ++
  bootstrapSlotOps.map Assignment.instr ++ parameterLogCode (e+144) bootstrapCount 12 ++
  bootstrapRootOps.map Assignment.instr ++ (copyBank 350 0 18).map Assignment.instr

set_option maxRecDepth 5000
set_option maxHeartbeats 1400000

end ExactPatternStream.ImplementationProof
end

/- Stage.AlternateLoopProgram -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow MeasureTheory

set_option maxRecDepth 32000
set_option maxHeartbeats 2000000

def publicPatternLoop (noChange : ℕ) (sweep cacheInit text : Program) (rawExit : Option ℕ := none) : Program :=
  let callback:=3312+sweep.length
  let dispatch:=callback+2858
  let setup:=dispatch+4
  let trained:=setup+cacheInit.length+1
  let pre:=firstPublicAdvanceProgram noChange setup (rawExit.getD trained) (trainingInputCode++sweep)
  patternPromotionProgram pre
    (patternPhaseCode 3310 trained ++ cacheInit ++ [.jmp 3310] ++ text) dispatch

set_option maxRecDepth 32000
set_option maxHeartbeats 2000000

end ExactPatternStream.ImplementationProof
end

/- Stage.PublicPatternLoopLayout -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow MeasureTheory
attribute [local irreducible] publicPatternLoop DynBrooks.run
set_option maxRecDepth 5000
set_option maxHeartbeats 700000

def publicTrainedLoop (noChange : ℕ) (sweep text : Program) (rawExit : Option ℕ := none) : Program :=
  let setup:=(3312+sweep.length)+2858+4
  publicPatternLoop noChange sweep (patternBootstrapCode setup) text rawExit

end ExactPatternStream.ImplementationProof
end

/- Stage.AlternatePublicLoop -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow MeasureTheory

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def PublicBootHandoff {σ w pr : ℕ} [NeZero pr] (P T : List (Fin σ)) (hm : 1≤ P.length)
    (Q : Program) (setup trained K : ℕ) (ω : Tape w) (s : Seeds σ P.length × ZMod pr) : Prop :=
  let m:=P.length
  let n:=T.length
  let g:=w/(2*hashQ (hashB σ m))
  let head:=P[0]'hm
  P≠List.replicate m head →
  let j:=P.findIdx (fun a=> decide (a≠head))
  let B:=seededBuild P T s.1
  let L:=lvl B 1
  ∃ c t,streamState Q P T ω j=some c ∧
    let f:=feed c [(streamWords P T).getD j 0]
    let z:=run Q ω f t
    z.pc=(if j+1=m then trained else setup) ∧ z.input=[] ∧ z.output=[] ∧
    FirstTrainingTop z σ m L.w s.2.val pr (patternHead L) ∧
    z.mem 37=packedLabelWord w σ m 1 (patternHead L) ∧
    (z.mem 258).toNat=j ∧ (z.mem 272).toNat=s.2.val ∧ (z.mem 273).toNat=pr ∧
    FirstRecordCursor σ m pr ω s.2 z.coinPos ∧
    FirstRecordSampler z σ m (j+1) g (hashRounds ((j+2)*levelBits σ m 0) (hashB σ m)) ∧
    FirstPromotionStorage P T s.1 z ∧
    z.written⊆firstRecordArena σ m n j w g ∧
    (∀ a,Q[z.pc]?=some (.read a) → streamState Q P T ω (j+1)=some z) ∧
    ∀ h≤ t,(spaceBits w (run Q ω f h):ℝ)≤ K*Real.logb 2 n*Real.logb 2 (Real.logb 2 n)

def PublicLockHandoff {σ w pr : ℕ} [NeZero pr] (P T : List (Fin σ)) (Q : Program)
    (callback dispatch K : ℕ) (ω : Tape w) (s : Seeds σ P.length × ZMod pr) : Prop :=
  let m:=P.length
  let n:=T.length
  let seed:=s.1
  let B:=seededBuild P T seed
  ∀ i,let j:=i+1
    let L:=lvl B j
    let D:=lvl B (j+1)
    j< topIndex B → ∀ (c : Config w) (fuel : ℕ) (payload : ℕ→List Bool) (initial : ℕ→ℕ),
    c.pc=callback → PatternPassStorage P T seed j c payload initial →
    c.mem 13=BitVec.ofNat w L.w → c.mem 15=BitVec.ofNat w (fuel+1) →
    c.written⊆trainedParentArena w σ m n B j → PromotionRowCursor σ m pr ω s.2 j c.coinPos →
    ∃ before incoming,trainingStageTrace B j=before++[.done incoming] ∧
    (c.mem 0=packedLabelWord w σ m j incoming → c.mem 8=1 →
    trainingProbeRep (packedLabelWord w σ m j) c ((before.filterMap LevelEvent.done?).foldl probeRead (.symbol (patternHead L))) →
    ∃ t,let z:=run Q ω c t
      z.pc=dispatch ∧ PromotionTopAt z σ m (j+1) D.w fuel (patternHead D) (c.mem 16) (c.mem 17) (c.mem 32) ∧
      z.mem 37=packedLabelWord w σ m (j+1) (patternHead D) ∧ z.input=c.input ∧ z.output=c.output ∧
      PromotionRowCursor σ m pr ω s.2 (j+1) z.coinPos ∧
      (∃ row,PatternPassStorage P T seed (j+1) z (Function.update payload j row) initial ∧
        ∀ u< row.length, u< countHashBits σ m j L.c ∨ 2*countHashBits σ m j L.c≤ u →
          row[u]?.getD false=(promotionInitialRow (w:=w) P T seed j)[u]?.getD false) ∧
      z.mem 170=c.mem 170 ∧ z.mem 172=c.mem 172 ∧
      ∀ u≤ t,(run Q ω c u).written⊆trainedParentArena w σ m n B (j+1) ∧
        (spaceBits w (run Q ω c u):ℝ)≤ K*Real.logb 2 n*Real.logb 2 (Real.logb 2 n))

end ExactPatternStream.ImplementationProof
end

/- Stage.ReaderLane -/
section
namespace ExactPatternStream.ImplementationProof
open Dispatch
variable {I : Type}

structure ReaderMemory (D : Type) where
  run : ℕ
  active : Bool
  remaining : ℕ
  work : D

def packReader {c : ℕ} {D : Type} (q : TriggerState c) (r : ℕ) (d : D) : ReaderMemory D :=
  ⟨q.1.val,q.2,r,d⟩

def readerStage {D : Type} (u v marker : Label) (c : ℕ) (item : I)
    (init : D) (step : D→Label→D) (finish : D→Label)
    (mem : ReaderMemory D) : FlatStage I (ReaderMemory D) where
  item := item
  state := mem
  update st a :=
    let q : TriggerState c := (⟨st.run%(c+2),Nat.mod_lt _ (by omega)⟩,st.active)
    let d := st.work
    let p := fusedPacket c init step finish marker a (triggerHit u v c q a) st.remaining d
    (packReader (triggerRead u c q a) p.remaining p.state.1,p.padding,p.complete.map Prod.fst)

end ExactPatternStream.ImplementationProof
end

/- Stage.PromotionLane -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport Dispatch

def discoveryParent {D : Type} (finish : D→Label) (step : D→Label→D) (init : D)
    (h u : Label) (c : ℕ) (v : Label) :=
  finish (step (((fun d=> step d u)^[c]) (step init h)) v)

def discoveryLane {D I : Type} (u v marker : Label) (c : ℕ) (item : I)
    (init : D) (step : D→Label→D) (finish : D→Label) :=
  readerStage u v marker c item init step finish (packReader (c:=c) (0,alphaOf v) (c+1) init)

end ExactPatternStream.ImplementationProof
end

/- Stage.FlatLane -/
section
namespace ExactPatternStream.ImplementationProof
open Dispatch
variable {I : Type}

structure LaneMemory where
  run : ℕ
  active : Bool
  remaining : ℕ
  work : List Bool

def packLane {c b : ℕ} (q : TriggerState c) (r : ℕ) (d : Fin b → Bool) : LaneMemory :=
  ⟨q.1.val,q.2,r,List.ofFn d⟩

def laneStage {b : ℕ} (u v marker : Label) (c : ℕ) (item : I)
    (init : Fin b→Bool) (step : (Fin b→Bool)→Label→(Fin b→Bool)) (finish : (Fin b→Bool)→Label)
    (mem : LaneMemory) : FlatStage I LaneMemory where
  item := item
  state := mem
  update st a :=
    let q : TriggerState c := (⟨st.run%(c+2),Nat.mod_lt _ (by omega)⟩,st.active)
    let d := fun j : Fin b => st.work.getD j.val false
    let p := fusedPacket c init step finish marker a (triggerHit u v c q a) st.remaining d
    (packLane (triggerRead u c q a) p.remaining p.state.1,p.padding,p.complete.map Prod.fst)

end ExactPatternStream.ImplementationProof
end

/- Stage.CanonicalTrainingInstaller -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport Dispatch

noncomputable def canonicalRowInstaller {σ m : ℕ} (seed : Seeds σ m) (n : ℕ) :
    RowInstaller LaneMemory := fun row =>
  let e := canonicalParent σ m row.index row.count n row.symbol row.next
  let init := e.init (levelSeed seed row.index ((row.count+2)*levelBits σ m row.index))
  let finish (d : Fin e.bits→Bool) :=
    let out := e.out d
    Label.node out.1 out.2.1 out.2.2
  let lane := laneStage row.symbol row.next (.marker row.index) row.count
    (.padding row.width : LeafItem) init e.step finish
    (packLane (c := row.count) (0,alphaOf row.next) (row.count+1) init)
  (lane,discoveryParent finish e.step init row.head row.symbol row.count row.next)

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainingBankCanonical -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport Dispatch

def lemma92TrainingBankCanonical_LegalProbe : Probe → Prop
  | .first | .symbol _ => True
  | .counting _ _ c => 0< c
  | .fixed _ u c v => 0< c ∧ u≠v

def LearnedRow.text (row : LearnedRow) : TextLayer :=
  ⟨row.index,row.width,row.count,row.symbol,row.next⟩

def LearnedResult.pattern {p : ℕ} (r : LearnedResult p) : LearnedPattern p :=
  ⟨r.rows.map LearnedRow.text,(stoppedRun r.probe).1,(stoppedRun r.probe).2,r.digest⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainingTerminalProbe -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport SoundProof CompletenessProof Dispatch

def lemma92TrainingTerminalProbe_terminalReading {p : ℕ} (z : LearnedResult p) := (z.probe,z.digest)

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainingPrefixRows -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport SoundProof CompletenessProof Dispatch

def hierarchyRow (L : Level) : LearnedRow :=
  ⟨L.i,L.w,patternHead L,L.u,L.c,L.v⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainingPrefixLock -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport SoundProof CompletenessProof Dispatch

def LiveTraining {S : Type} {p : ℕ} (m used : ℕ) (state : TrainingState S p) : Prop :=
  ∃ fs rows top, state=.reading fs rows top ∧ fs.length=rows.length ∧
    top.index=rows.length ∧ top.fuel+rows.length=m+2 ∧ rows.length≤ used ∧ top.probe.locked=false

end ExactPatternStream.ImplementationProof
end

/- Stage.AlternatePublicLock -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow MeasureTheory

def PublicPrefixLockHandoff {σ w pr : ℕ} [NeZero pr] (P T : List (Fin σ)) (Q : Program)
    (callback dispatch K : ℕ) (ω : Tape w) (s : Seeds σ P.length × ZMod pr) : Prop :=
  let m:=P.length
  let n:=T.length
  let seed:=s.1
  let B:=seededBuild P T seed
  let initialState : TrainingState LaneMemory pr := .reading [] [] ⟨m+2,0,1,.symbol .guard,(0,0)⟩
  ∀ atInput (earlier : atInput< m) (fs : PatternBank LaneMemory) (rows : List LearnedRow) (top : TopRegisters pr),
    ((P.take atInput).map Fin.val).foldl (trainingTick (canonicalRowInstaller seed n) s.2) initialState=.reading fs rows top →
    (trainSweep s.2 fs top.probe top.digest P[atInput].val).2.2.2=true →
    ∀ i, top.index=i+1 →
      let j:=i+1
      let L:=lvl B j
      let D:=lvl B (j+1)
      ∀ (c : Config w) (payload : ℕ→List Bool) (initial : ℕ→ℕ),
        c.pc=callback → PatternPassStorage P T seed j c payload initial →
        c.mem 13=BitVec.ofNat w top.width → c.mem 15=BitVec.ofNat w top.fuel →
        c.written⊆trainedParentArena w σ m n B j → PromotionRowCursor σ m pr ω s.2 j c.coinPos →
        c.mem 8=1 → trainingProbeRep (packedLabelWord w σ m j) c top.probe →
        (∀ v,(packetSweep fs (some (.raw P[atInput].val))).2.parent=some v →
          c.mem 0=packedLabelWord w σ m j v) →
        ∃ t,let z:=run Q ω c t
          z.pc=dispatch ∧ PromotionTopAt z σ m (j+1) D.w (top.fuel-1) (patternHead D) (c.mem 16) (c.mem 17) (c.mem 32) ∧
          z.mem 37=packedLabelWord w σ m (j+1) (patternHead D) ∧ z.input=c.input ∧ z.output=c.output ∧
          PromotionRowCursor σ m pr ω s.2 (j+1) z.coinPos ∧
          (∃ row,PatternPassStorage P T seed (j+1) z (Function.update payload j row) initial ∧
            ∀ u< row.length, u< countHashBits σ m j L.c ∨ 2*countHashBits σ m j L.c≤ u →
              row[u]?.getD false=(promotionInitialRow (w:=w) P T seed j)[u]?.getD false) ∧
          z.mem 170=c.mem 170 ∧ z.mem 172=c.mem 172 ∧
          ∀ u≤ t,(run Q ω c u).written⊆trainedParentArena w σ m n B (j+1) ∧
            (spaceBits w (run Q ω c u):ℝ)≤ K*Real.logb 2 n*Real.logb 2 (Real.logb 2 n)

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassBootstrapSiteDefs -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SeedRow
set_option maxRecDepth 7000
set_option maxHeartbeats 3500000
structure PatternBootstrapAt (Q : Program) (e : ℕ) : Prop where
  save : ∀ i<(copyBank 0 350 18).length,Q[e+i]?=(copyBank 0 350 18)[i]?.map Assignment.instr
  start : ∀ i<(bootstrapStartOps).length,Q[(e+18)+i]?=(bootstrapStartOps)[i]?.map Assignment.instr
  params : ParameterLogsAt Q (e+21)
  values : ∀ i<(bootstrapParamOps).length,Q[(e+78)+i]?=(bootstrapParamOps)[i]?.map Assignment.instr
  sum : ParameterLogAt Q (e+92) parameterSumOps 12
  area : ∀ i<(bootstrapBaseOps).length,Q[(e+103)+i]?=(bootstrapBaseOps)[i]?.map Assignment.instr
  length : ParameterLogAt Q (e+119) bootstrapTextLength 12
  exponent : ParameterLogAt Q (e+130) bootstrapExponent 12
  slot : ∀ i<(bootstrapSlotOps).length,Q[(e+141)+i]?=(bootstrapSlotOps)[i]?.map Assignment.instr
  count : ParameterLogAt Q (e+144) bootstrapCount 12
  root : ∀ i<(bootstrapRootOps).length,Q[(e+156)+i]?=(bootstrapRootOps)[i]?.map Assignment.instr
  restore : ∀ i<(copyBank 350 0 18).length,Q[(e+181)+i]?=(copyBank 350 0 18)[i]?.map Assignment.instr

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassBootstrapExec -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SeedRow

structure BootExec {w : ℕ} (Q : Program) (ω : ℕ→BitVec w) (a z : Config w) : Prop where
  reach : Reach Q ω a z
  input : z.input=a.input
  output : z.output=a.output
  coins : z.coinPos=a.coinPos
  writes : z.written⊆a.written∪Finset.range 368

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassBootstrapSites -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SeedRow
set_option maxRecDepth 5000
set_option maxHeartbeats 1400000

def lemma92PatternPassBootstrapSites_CodeAt (Q : Program) (e : ℕ) (xs : Program) := ∀ i< xs.length,Q[e+i]?=xs[i]?

end ExactPatternStream.ImplementationProof
end

/- Stage.AlternatePublicBoot -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow MeasureTheory

set_option maxRecDepth 6500
set_option maxHeartbeats 4000000
attribute [local irreducible] publicPatternLoop DynBrooks.run

def PublicFirstPatternRead {σ w pr : ℕ} [NeZero pr] (P T : List (Fin σ)) (hm : 1≤ P.length)
    (Q : Program) (K : ℕ) (ω : Tape w) (s : Seeds σ P.length × ZMod pr) : Prop :=
  let m:=P.length
  let n:=T.length
  let head:=P[0]'hm
  let j:=P.findIdx (fun a=> decide (a≠head))
  let B:=seededBuild P T s.1
  let L:=lvl B 1
  P≠List.replicate m head → j+1< m →
    ∃ c z t row initial, streamState Q P T ω j=some c ∧
      let f:=feed c [(streamWords P T).getD j 0]
      run Q ω f t=z ∧ streamState Q P T ω (j+1)=some z ∧
      z.pc=3310 ∧ z.input=[] ∧ z.output=[] ∧ FirstTrainingTop z σ m L.w s.2.val pr (patternHead L) ∧
      z.mem 37=packedLabelWord w σ m 1 (patternHead L) ∧ (z.mem 170).toNat=n ∧ (z.mem 172).toNat=m-(j+1) ∧
      PatternPassStorage P T s.1 1 z (Function.update (fun _=>[]) 0 row) initial ∧
      PromotionRowCursor σ m pr ω s.2 1 z.coinPos ∧
      (∀ u< row.length, u< countHashBits σ m 0 (lvl B 0).c ∨ 2*countHashBits σ m 0 (lvl B 0).c≤ u →
        row[u]?.getD false=(promotionInitialRow (w:=w) P T s.1 0)[u]?.getD false) ∧
      ∀ u≤ t, (run Q ω f u).written⊆trainedParentArena w σ m n B 1 ∧
        (spaceBits w (run Q ω f u):ℝ)≤ K*Real.logb 2 n*Real.logb 2 (Real.logb 2 n)

end ExactPatternStream.ImplementationProof
end

/- Stage.RawDigestRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks OnlineReport

def rawDigestOps : List Assignment :=
  eqOps 21 17 19 ++
  [⟨.sub,22,8,21⟩,⟨.mul,23,18,26⟩,⟨.add,23,23,28⟩,⟨.mod,23,23,27⟩,
   ⟨.mul,23,23,22⟩,⟨.mul,18,18,21⟩,⟨.add,18,18,23⟩,⟨.add,17,17,22⟩]

end ExactPatternStream.MachineProof
end

/- Stage.RawInputRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof

def rawInputCode : Program := [.read 28,.sub 0 28 8,.bor 7 8 8]

end ExactPatternStream.MachineProof
end

/- Stage.RawReportRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof OnlineReport

def rawReportOps : List Assignment :=
  [⟨.add,21,3,8⟩] ++ eqOps 22 4 3 ++ eqOps 23 4 21 ++
  [⟨.mul,22,22,5⟩,⟨.mul,23,23,6⟩,⟨.or,22,22,23⟩] ++
  eqOps 23 24 19 ++ eqOps 25 17 19 ++ [⟨.sub,23,8,23⟩,⟨.mul,22,22,23⟩,⟨.mul,22,22,25⟩] ++
  eqOps 25 18 20 ++ [⟨.mul,16,22,25⟩]

def rawLeafProcessingOps : List Assignment :=
  (⟨.or,24,17,17⟩ : Assignment) :: (rawDigestOps ++ rawReportOps)

def textLeafInputCode : Program := rawInputCode ++ rawLeafProcessingOps.map Assignment.instr

end ExactPatternStream.MachineProof
end

/- Stage.ReportClockRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

def reporterEmitCode (base ret : ℕ) : Program :=
  [.sub 33 32 8,.bltz 33 (base+4),.sub 32 32 8,.jmp ret,.write 16,.jmp ret]

end ExactPatternStream.MachineProof
end

/- Stage.TerminalPublicCode -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

def rootDoneOps := triggerOps ++ doneReportOps

def rootEmitPC (readPC : ℕ) := readPC + textLeafInputCode.length + rootDoneOps.length

def rootTextCode (readPC : ℕ) : Program := textLeafInputCode ++
  rootDoneOps.map Assignment.instr ++ reporterEmitCode (rootEmitPC readPC) readPC

end ExactPatternStream.MachineProof
end

/- Stage.PaddingReportRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof OnlineReport

def paddingFinishOps : List Assignment :=
  [⟨.add,21,3,8⟩] ++ eqOps 22 4 3 ++ eqOps 23 4 21 ++
  [⟨.mul,22,22,5⟩,⟨.mul,23,23,6⟩,⟨.or,22,22,23⟩] ++
  eqOps 23 24 19 ++ eqOps 25 17 19 ++
  [⟨.sub,23,8,23⟩,⟨.mul,22,22,23⟩,⟨.mul,22,22,25⟩] ++
  eqOps 25 18 20 ++ [⟨.mul,22,22,25⟩,⟨.or,16,16,22⟩]

def reporterPaddingCode (entry : ℕ) : Program :=
  .bor 24 17 17 :: (reporterPaddingKernel.map (offsetInstr (entry+1)) ++
    paddingFinishOps.map Assignment.instr)

def reporterPaddingFootprint : Finset ℕ :=
  insert 24 (reporterPaddingCells ∪ regCells paddingFinishOps)

end ExactPatternStream.MachineProof
end

/- Stage.ReportInitRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof OnlineReport

def reporterInitOps : List Assignment :=
  [⟨.sub,4,8,8⟩,⟨.or,5,30,30⟩,⟨.or,2,1,1⟩,⟨.or,17,4,4⟩,⟨.or,18,4,4⟩] ++
  eqOps 21 3 4 ++ eqOps 22 19 4 ++ eqOps 23 20 4 ++
  [⟨.mul,16,21,22⟩,⟨.mul,16,16,23⟩,⟨.mul,16,16,5⟩]

end ExactPatternStream.MachineProof
end

/- Stage.ReporterInvariant -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof OnlineReport

def reporterParameterCells : Finset ℕ := {3,6,8,19,20,26,27}

def reporterStateCells : Finset ℕ := reporterParameterCells ∪ {4,5,16,17,18}

structure ReporterParameters {w p : ℕ} (c : ℕ) (a : ZMod p) (pat : ℕ × ZMod p)
    (u : Label) (mem : ℕ → BitVec w) : Prop where
  count : mem 3 = BitVec.ofNat w c
  alpha : mem 6 = bitWord w (alphaOf u)
  unit : mem 8 = 1
  targetSize : (mem 19).toNat = pat.1
  targetValue : (mem 20).toNat = pat.2.val
  base : (mem 26).toNat = a.val
  prime : (mem 27).toNat = p

structure ReporterMemory {w p c : ℕ} (a : ZMod p) (pat : ℕ × ZMod p) (u : Label)
    (r : BareLatch p c) (mem : ℕ → BitVec w) : Prop where
  parameters : ReporterParameters c a pat u mem
  runSize : mem 4 = BitVec.ofNat w r.run.1.val
  boundary : mem 5 = bitWord w r.run.2
  hit : mem 16 = bitWord w r.hit
  digestSize : (mem 17).toNat = r.digest.1
  digestValue : (mem 18).toNat = r.digest.2.val
  clipped : r.digest.1 ≤ pat.1

structure ReporterResult {w p c : ℕ} (z d : Config w) (ret : ℕ) (pending : List ℕ)
    (cells : Finset ℕ) (a : ZMod p) (pat : ℕ × ZMod p) (u : Label) (r : BareLatch p c) : Prop where
  pc : d.pc = ret
  input : d.input = pending
  output : d.output = z.output
  coins : d.coinPos = z.coinPos
  footprint : d.written ⊆ z.written ∪ cells
  frame : ∀ j, j ∉ cells → d.mem j = z.mem j
  memory : ReporterMemory a pat u r d.mem

def textLeafCells : Finset ℕ := {0,7,28} ∪ regCells rawLeafProcessingOps

def reporterDoneCells : Finset ℕ := regCells triggerOps ∪ regCells doneReportOps

end ExactPatternStream.MachineProof
end

/- Stage.TerminalPublicText -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks OnlineReport ImplementationProof

def rootReporterStep {σ p c : ℕ} (a : ZMod p) (pat : ℕ × ZMod p) (u : Label)
    (r : BareLatch p c) (x : Fin σ) : BareLatch p c :=
  bareStep a pat u (bareStep a pat u r (.leaf (.one (.sym x.val)))) (.done (.raw x.val))

structure RootReporterState {σ w p c : ℕ} (a : ZMod p) (pat : ℕ × ZMod p) (u : Label)
    (r : BareLatch p c) (z : Config w) : Prop where
  memory : ReporterMemory a pat u r z.mem
  symbol : ∀ x : Fin σ, BitVec.ofNat w x.val = z.mem 1 ↔ Label.raw x.val = u
  copy : z.mem 2 = z.mem 1

end ExactPatternStream.MachineProof
end

/- Stage.AlternateNoChangeReset -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof OnlineReport SeedRow

def noChangeReporterOps : List Assignment :=
  [⟨.or,3,2,2⟩,⟨.or,2,1,1⟩,⟨.one,6,0,0⟩,⟨.one,5,0,0⟩,⟨.one,8,0,0⟩,⟨.add,27,171,8⟩,
   ⟨.xor,4,8,8⟩,⟨.xor,16,8,8⟩,⟨.xor,17,8,8⟩,⟨.xor,18,8,8⟩,
   ⟨.xor,19,8,8⟩,⟨.xor,20,8,8⟩,⟨.xor,26,8,8⟩]

end ExactPatternStream.ImplementationProof
end

/- Stage.AlternateCompleteProgram -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow MeasureTheory

def noChangeAddress (sweep text : Program) : ℕ:=
  ((3312+sweep.length)+2858+4)+200+text.length

def rawFinalAddress (sweep text : Program) : ℕ:=
  let readPC:=noChangeAddress sweep text+noChangeReporterOps.length
  readPC+(rootTextCode readPC).length

def rawFinalFooter (sweep text : Program) : Program:=
  patternBootstrapCode (rawFinalAddress sweep text)++[.jmp ((3312+sweep.length)+2858+4+200)]

def homogeneousReporterPrefix (sweep text : Program) : Program :=
  publicTrainedLoop (noChangeAddress sweep text) sweep text (some (rawFinalAddress sweep text))++noChangeReporterOps.map Assignment.instr

def completePatternProgram (sweep text : Program) : Program :=
  let pre:=homogeneousReporterPrefix sweep text
  pre++rootTextCode pre.length++rawFinalFooter sweep text

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000
attribute [local irreducible] publicPatternLoop

end ExactPatternStream.ImplementationProof
end

/- Stage.TextLaneClear -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks PackedRAM HashProof

def textClearCode (e : ℕ) : Program :=
  [.sub 24 24 23, .bltz 24 (e+35)] ++ seedClearCode ++ [.add 20 20 23, .jmp e]

end ExactPatternStream.MachineProof
end

/- Stage.SweepPassControl -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof SoundProof

def sweepFinishOps : List Assignment :=
  [⟨.sub,16,20,20⟩] ++ eqOps 17 20 16 ++
  [⟨.mul,21,14,20⟩,⟨.sub,18,8,14⟩,⟨.mul,18,18,17⟩,⟨.add,22,14,18⟩,
   ⟨.add,23,3,8⟩,⟨.mul,23,22,23⟩,⟨.sub,18,8,22⟩,
   ⟨.sub,19,20,8⟩,⟨.mul,19,18,19⟩,⟨.add,23,23,19⟩]

def sweepControlOps : List Assignment := triggerOps ++ sweepFinishOps

end ExactPatternStream.MachineProof
end

/- Stage.SweepPassStore -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof PackedRAM HashProof

def sweepControlWord (w g run : ℕ) (flag : Bool) (remaining : ℕ) : BitVec w :=
  (BitVec.ofNat w remaining <<< (g+g+1)) |||
    (BitVec.ofNat w (run+run) + bitWord w flag)

def sweepStoreArgs : List Assignment :=
  [⟨.one,8,0,0⟩,⟨.add,9,24,24⟩,⟨.add,9,9,8⟩,⟨.shl,15,23,9⟩,
   ⟨.add,10,4,4⟩,⟨.add,10,10,5⟩,⟨.or,15,15,10⟩,⟨.add,4,9,24⟩,
   ⟨.or,1,27,27⟩,⟨.or,2,25,25⟩,⟨.or,3,26,26⟩]

def sweepStoreCode : Program := sweepStoreArgs.map Assignment.instr ++ putFieldCode

end ExactPatternStream.MachineProof
end

/- Stage.SweepPassState -/
section
namespace ExactPatternStream.MachineProof
open ImplementationProof PackedRAM

structure SweepControlAt {w c : ℕ} (mem : ℕ→BitVec w) (base pos g : ℕ)
    (q : TriggerState c) (r : ℕ) : Prop where
  trigger : ∀ j< g+1,readBit mem base (pos+j)=(2*q.1.val+q.2.toNat).testBit j
  remain : ∀ j< g,readBit mem base (pos+(g+g+1)+j)=r.testBit j

end ExactPatternStream.MachineProof
end

/- Stage.TextLaneResetControl -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof PackedRAM HashProof

def textLaneResetOps : List Assignment :=
  [⟨.one,8,0,0⟩, ⟨.sub,4,8,8⟩, ⟨.div,5,28,28⟩, ⟨.sub,5,8,5⟩,
   ⟨.add,23,32,8⟩]

def textLaneResetCode : Program := textLaneResetOps.map Assignment.instr ++ sweepStoreCode

end ExactPatternStream.MachineProof
end

/- Stage.TextLaneResetPhase -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks PackedRAM HashProof ImplementationProof

def lemma92TextLaneResetPhase_resetArgs (start size : ℕ) : List Assignment :=
  [⟨.or,20,start,start⟩, ⟨.or,21,44,44⟩, ⟨.or,22,45,45⟩,
   ⟨.one,23,0,0⟩, ⟨.or,24,size,size⟩]

def resetSliceCode (e start size : ℕ) : Program :=
  (lemma92TextLaneResetPhase_resetArgs start size).map Assignment.instr ++ textClearCode (e+5)

structure ResetRangeOperands {w : ℕ} (c : Config w) (base : ℕ) where
  word : (c.mem 44).toNat=w
  heap : (c.mem 45).toNat=base

def resetLaneArea (base limit w : ℕ) := Finset.range 33 ∪ guardedRecordArea base limit w

structure ResetLaneRun {w : ℕ} (Q : Program) (ω : ℕ→BitVec w) (base limit : ℕ) (c d : Config w) : Prop where
  reach : Reach Q ω c d
  input : d.input=c.input
  output : d.output=c.output
  coin : d.coinPos=c.coinPos
  keep : ∀ r,33≤ r → r< base → d.mem r=c.mem r
  writes : d.written⊆c.written∪resetLaneArea base limit w

end ExactPatternStream.MachineProof
end

/- Stage.TextLaneReset -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks PackedRAM HashProof ImplementationProof

def lemma92TextLaneReset_textControlArgs : List Assignment :=
  [⟨.or,24,47,47⟩,⟨.or,25,44,44⟩,⟨.or,26,45,45⟩,
   ⟨.or,27,46,46⟩,⟨.or,28,48,48⟩,⟨.or,32,49,49⟩]

def resetTextRecordCode (e : ℕ) : Program :=
  resetSliceCode e 40 41 ++ (resetSliceCode (e+40) 42 43 ++
    (lemma92TextLaneReset_textControlArgs.map Assignment.instr ++ textLaneResetCode))

structure ResetRecordOperands {w : ℕ} (a : Config w) (base start h u g tail i c : ℕ) : Prop where
  hashStart : (a.mem 40).toNat=start+h
  hashSize : (a.mem 41).toNat=h
  tailStart : (a.mem 42).toNat=start+2*h+2*u+(3*g+1)
  tailSize : (a.mem 43).toNat=tail
  word : (a.mem 44).toNat=w
  heap : (a.mem 45).toNat=base
  controlStart : (a.mem 46).toNat=start+2*h+2*u
  depth : (a.mem 47).toNat=g
  level : (a.mem 48).toNat=i
  count : a.mem 49=BitVec.ofNat w c

end ExactPatternStream.MachineProof
end

/- Stage.TextLaneResetLayout -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof PackedRAM CounterProof

def resetLayoutOps : List Assignment :=
  [⟨.or,44,2,2⟩,⟨.or,45,3,3⟩,⟨.or,47,10,10⟩,⟨.or,48,14,14⟩,⟨.or,49,12,12⟩,
   ⟨.add,38,10,10⟩,⟨.add,38,38,10⟩,⟨.add,39,38,35⟩,⟨.mul,41,34,39⟩,
   ⟨.add,46,1,41⟩,⟨.add,46,46,36⟩,⟨.add,46,46,36⟩,⟨.shr,41,41,8⟩,⟨.add,40,1,41⟩,
   ⟨.add,42,46,38⟩,⟨.add,42,42,8⟩,⟨.add,43,10,8⟩,⟨.mul,43,43,37⟩,
   ⟨.add,39,8,8⟩,⟨.add,39,39,39⟩,⟨.add,39,39,8⟩,⟨.add,43,43,39⟩,⟨.add,50,42,43⟩]

end ExactPatternStream.MachineProof
end

/- Stage.TextPassAccumulator -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

def textAccumulateCode (base : ℕ) : Program :=
  [.sub 233 232 230, .udiv 233 233 231, .sub 233 233 21,
   .bltz 233 (base+7), .mul 233 21 231, .add 230 230 233,
   .jmp (base+8), .bor 230 232 232]

end ExactPatternStream.MachineProof
end

/- Stage.TextPassCursor -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof PackedRAM CounterProof

structure TextScanConstants {w : ℕ} (σ m n base height : ℕ) (mem : ℕ→BitVec w) : Prop where
  heightWord : (mem 235).toNat=height
  unit : mem 237=1
  word : (mem 238).toNat=w
  heap : (mem 239).toNat=base
  slots : (mem 244).toNat=slotBits (kCnt σ m) n
  precision : (mem 256).toNat=kCnt σ m
  scale : mem 245=BitVec.ofNat w (340*hashB σ m)
  prime : (mem 246).toNat=hashPrime (hashB σ m)
  alphabet : (mem 247).toNat=σ
  exponent : (mem 248).toNat=expBits σ m
  radix : (mem 249).toNat=2^(kCnt σ m+1)
  rootTerm : mem 250=BitVec.ofNat w (bigL σ m)
  rootBits : mem 251=BitVec.ofNat w (levelBits σ m 0)
  upperBits : mem 252=BitVec.ofNat w (levelBits σ m 1)

structure TextScanPointer {w : ℕ} (σ m i pos width : ℕ) (mem : ℕ→BitVec w) : Prop where
  index : (mem 236).toNat=i
  address : (mem 240).toNat=pos
  nodeWidth : (mem 231).toNat=width
  root : mem 253=BitVec.ofNat w (if i=0 then bigL σ m else 0)
  label : mem 254=BitVec.ofNat w (levelBits σ m i)

structure TextParsedRow {w : ℕ} (σ m i c base start : ℕ) (child : BitVec w)
    (mem : ℕ→BitVec w) : Prop where
  address : (mem 1).toNat=start
  word : (mem 2).toNat=w
  heap : (mem 3).toNat=base
  unit : mem 8=1
  depth : (mem 10).toNat=Nat.clog 2 (c+2)
  count : (mem 12).toNat=c
  index : (mem 14).toNat=i
  prime : (mem 32).toNat=hashPrime (hashB σ m)
  scale : mem 34=BitVec.ofNat w (340*hashB σ m)
  root : mem 35=BitVec.ofNat w (if i=0 then bigL σ m else 0)
  bits : mem 36=BitVec.ofNat w (levelBits σ m i)
  incoming : mem 37=child
  exponent : (mem 38).toNat=expBits σ m
  alphabet : (mem 39).toNat=σ
  indexCopy : (mem 40).toNat=i
  radix : (mem 42).toNat=2^(kCnt σ m+1)

def readTextRowStart : List Assignment :=
  [⟨.or,1,240,240⟩,⟨.or,2,238,238⟩,⟨.or,3,239,239⟩,⟨.or,14,236,236⟩,
   ⟨.or,34,245,245⟩,⟨.or,35,253,253⟩,⟨.or,36,254,254⟩,⟨.or,37,244,244⟩]

def readTextRowReturn : List Assignment :=
  [⟨.or,240,50,50⟩,⟨.add,33,12,8⟩,⟨.add,33,33,8⟩,⟨.mul,241,33,231⟩,
   ⟨.or,23,249,249⟩,⟨.or,25,238,238⟩,⟨.or,26,239,239⟩,⟨.or,27,244,244⟩,
   ⟨.or,28,256,256⟩,⟨.or,30,42,42⟩,⟨.or,31,10,10⟩,⟨.or,32,246,246⟩,
   ⟨.or,37,242,242⟩,⟨.or,38,248,248⟩,⟨.or,39,247,247⟩,⟨.or,40,236,236⟩,⟨.or,42,249,249⟩]

def readTextRowCode (entry : ℕ) : Program :=
  readTextRowStart.map Assignment.instr ++ scanCountCode.map (offsetInstr (entry+8)) ++
    resetLayoutOps.map Assignment.instr ++ readTextRowReturn.map Assignment.instr

structure TextRowAt (Q : Program) (entry : ℕ) : Prop where
  start : ∀ j<8,Q[entry+j]?=readTextRowStart[j]?.map Assignment.instr
  scan : AtBoundary Q scanCountCode (entry+8) 29
  size : ∀ j<23,Q[entry+37+j]?=resetLayoutOps[j]?.map Assignment.instr
  restore : ∀ j<17,Q[entry+60+j]?=readTextRowReturn[j]?.map Assignment.instr

end ExactPatternStream.MachineProof
end

/- Stage.StackRunImage -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM

def stackSpan (w base off last : ℕ) : Finset ℕ :=
  Finset.range 30 ∪ Finset.Icc (base + off / w) (base + last / w + 1)

structure StackRunImage {w : ℕ} (c d : Config w) (ret base off width last : ℕ)
    (digits : List ℕ) : Prop where
  pc : d.pc = ret
  input : d.input = c.input
  output : d.output = c.output
  coin : d.coinPos = c.coinPos
  image : SlotsAt d.mem base off width digits
  outside : ∀ j, j < off ∨ last + width ≤ j → readBit d.mem base j = readBit c.mem base j
  writes : d.written ⊆ c.written ∪ stackSpan w base off last
  saved : ∀ i ∈ ({23,25,26,27,28} : Finset ℕ), d.mem i = c.mem i

end ExactPatternStream.CounterProof
end

/- Stage.StackNonrootPrefix -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM

def stackPrefixCells : Finset ℕ := {8,14} ∪ loadSlotCells

end ExactPatternStream.CounterProof
end

/- Stage.StackReturnBranch -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM HashProof

def stackReturnCells (base off w : ℕ) : Finset ℕ :=
  stackPrefixCells ∪ putFieldCells base off w

structure StackReturnFacts {w : ℕ} (c d : Config w) (ret base off width : ℕ) : Prop where
  pc : d.pc = ret
  input : d.input = c.input
  output : d.output = c.output
  coin : d.coinPos = c.coinPos
  bits : ∀ j, readBit d.mem base j = if off ≤ j ∧ j < off + width then
    (c.mem 21).toNat.testBit (j-off) else readBit c.mem base j
  frame : ∀ i ∉ stackReturnCells base off w, d.mem i = c.mem i
  writes : d.written ⊆ c.written ∪ stackReturnCells base off w

end ExactPatternStream.CounterProof
end

/- Stage.CounterStackGroupTrace -/
section
namespace ExactPatternStream.CounterProof

structure SlotPushDomain (k N depth : ℕ) (q : SlotStack) (carry : ℕ) : Prop where
  depth_eq : q.1.length = depth
  fields : ∀ d ∈ q.1, d < 2 ^ slotBits k N
  root_fit : q.2 < 2 ^ slotBits k N
  carry_pos : 0 < carry
  carry_fit : carry < 2 ^ slotBits k N
  weight : slotMass k q.1 + slotWeight k q.2 + slotWeight k carry ≤ N

def emptySlotStack (k N depth : ℕ) : SlotStack :=
  (List.replicate depth 0, cellDigit (pack k N (0,0)))

def GroupSlotTrace (k N : ℕ) (xs : List (ℕ × ℕ)) : Prop :=
  let depth := Nat.clog 2 xs.length
  let padded := xs ++ List.replicate (2^depth-xs.length) (0,0)
  let start := emptySlotStack k N depth
  (∀ pre z post, padded = pre ++ z :: post →
    SlotPushDomain k N depth (pre.foldl (slotsRead k N) start) (cellDigit (pack k N z))) ∧
  decodeDigit k (padded.foldl (slotsRead k N) start).2 = sumK k xs

end ExactPatternStream.CounterProof

namespace ExactPatternStream.ImplementationProof
open CounterProof

end ExactPatternStream.ImplementationProof
end

/- Stage.StackPaddingLoop -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM

structure PadLoopAt (Q : Program) (entry done : ℕ) : Prop where
  test : ∀ j < 4,Q[entry+j]?=(stackPadTest done)[j]?
  setup : ∀ j < 7,Q[entry+4+j]?=(stackPushOps 32 30 31)[j]?.map Assignment.instr
  push : CounterStackAt Q (entry+11) entry

def stackPaddingCode (entry done : ℕ) : Program :=
  stackPadTest done ++ (stackPushOps 32 30 31).map Assignment.instr ++
    counterStackCode (entry+11) entry

structure PadParameters (w k base off width depth : ℕ) (c : Config w) : Prop where
  start : (c.mem 30).toNat=off
  height : (c.mem 31).toNat=depth
  radix : (c.mem 23).toNat=2^(k+1)
  ww : (c.mem 25).toNat=w
  area : (c.mem 26).toNat=base
  field : (c.mem 27).toNat=width
  precision : (c.mem 28).toNat=k

def padDomain (k N depth : ℕ) : ℕ → SlotStack → Prop
  | 0, _ => True
  | n+1, q => SlotPushDomain k N depth q 1 ∧ padDomain k N depth n (slotsRead k N q (0,0))

end ExactPatternStream.CounterProof
end

/- Stage.TextPassReadRow -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof PackedRAM CounterProof

def lemma92TextPassReadRow_preMoves : List (ℕ×ℕ) := [(1,240),(2,238),(3,239),(14,236),(34,245),(35,253),(36,254),(37,244)]

def lemma92TextPassReadRow_postMoves : List (ℕ×ℕ) := [(240,50),(23,249),(25,238),(26,239),(27,244),(28,256),
  (30,42),(31,10),(32,246),(37,242),(38,248),(39,247),(40,236),(42,249)]

def textReadCells := Finset.range 51 ∪ {240,241}

end ExactPatternStream.MachineProof
end

/- Stage.TextPassForward -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof PackedRAM

def textForwardGate (entry stop : ℕ) : Program :=
  [.bltz 234 (entry+2),.jmp stop,.sub 233 236 235,.bltz 233 (entry+5),.jmp stop]

def textForwardNext : List Assignment :=
  [⟨.or,242,37,37⟩,⟨.or,243,44,44⟩,⟨.sub,233,22,22⟩,⟨.sub,234,233,22⟩,
   ⟨.add,236,236,237⟩,⟨.or,231,241,241⟩,⟨.sub,253,237,237⟩,⟨.or,254,252,252⟩]

def textForwardStop (entry : ℕ) (row : ℕ→Program) := entry+82+(row (entry+82)).length+9

def textForwardCode (entry : ℕ) (row : ℕ→Program) : Program :=
  textForwardGate entry (textForwardStop entry row) ++ readTextRowCode (entry+5) ++ row (entry+82) ++
    textForwardNext.map Assignment.instr ++ [.jmp entry]

structure TextForwardAt (Q : Program) (entry : ℕ) (row : ℕ→Program) : Prop where
  gate : ∀ j<5,Q[entry+j]?=(textForwardGate entry (textForwardStop entry row))[j]?
  scanner : TextRowAt Q (entry+5)
  body : ∀ j<(row (entry+82)).length,Q[entry+82+j]?=(row (entry+82))[j]?
  advance : ∀ j<8,Q[entry+82+(row (entry+82)).length+j]?=textForwardNext[j]?.map Assignment.instr
  jump : Q[entry+82+(row (entry+82)).length+8]?=some (.jmp entry)

end ExactPatternStream.MachineProof
end

/- Stage.TextPassPacket -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport Dispatch

def lemma92TextPassPacket_pad {p c : ℕ} (a : ZMod p) (pat : ℕ × ZMod p) (u : Label)
    (r : BareLatch p c) (n : ℕ) := bareStep a pat u r (.leaf (.padding n))

def padWidth : LeafItem → ℕ
  | .padding k => k
  | .one _ => 0

def PaddingRows {S : Type} (fs : List (FlatStage LeafItem S)) : Prop :=
  ∀ f ∈ fs, f.item = .padding (padWidth f.item)

def textPacket {S : Type} (limit : ℕ) :
    List (FlatStage LeafItem S) → Option Label → ℕ →
      List (FlatStage LeafItem S) × ℕ × Option Label
  | fs, none, total => (fs,total,none)
  | [], some x, total => ([],total,some x)
  | f::fs, some x, total =>
    let z := f.update f.state x
    let next := textPacket limit fs z.2.2 (min limit (total+z.2.1*padWidth f.item))
    ({f with state:=z.1}::next.1,next.2)

def finishTextPacket {p c : ℕ} (a : ZMod p) (pat : ℕ × ZMod p) (u : Label)
    (r : BareLatch p c) (total : ℕ) (done : Option Label) : BareLatch p c :=
  let q := bareStep a pat u r (.leaf (.padding total))
  match done with
  | none => q
  | some x => bareStep a pat u q (.done x)

def packetTextTick {σ p c : ℕ} {S : Type} (a : ZMod p) (pat : ℕ × ZMod p) (u : Label)
    (st : List (FlatStage LeafItem S) × BareLatch p c) (x : Fin σ) :=
  let r := bareStep a pat u st.2 (.leaf (.one (.sym x.val)))
  let packet := textPacket pat.1 st.1 (some (.raw x.val)) 0
  (packet.1,finishTextPacket a pat u r packet.2.1 packet.2.2)

end ExactPatternStream.ImplementationProof
end

/- Stage.TextPassScanTypes -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof PackedRAM CounterProof SoundProof OnlineReport

def textConstantRegs : Finset ℕ := {235,237,238,239,244,245,246,247,248,249,250,251,252,256}

structure TextCarry {w : ℕ} (σ m i : ℕ) (x : Option Label) (mem : ℕ→BitVec w) : Prop where
  flag : (mem 234).msb=x.isSome
  value : ∀ y,x=some y → mem 242=packedLabelWord w σ m i y
  alpha : ∀ y,x=some y → mem 243=bitWord w (alphaOf y)
  legal : ∀ y,x=some y → Coded σ m i y

def TextBank (S : Type) (w : ℕ) := List (FlatStage LeafItem S) → (ℕ→BitVec w) → Prop

structure TextBankLayout {S : Type} (σ m n base h w : ℕ) (counts widths : ℕ→ℕ)
    (bank : TextBank S w) : Prop where
  same : ∀ {fs a b}, bank fs a → (∀ j,base≤ j → b j=a j) → bank fs b
  header : ∀ (ls : List (FlatStage LeafItem S)) (f : FlatStage LeafItem S) fs (d : Config w),
    bank (ls++f::fs) d.mem →
    HeaderImage d base (startBit (countRecordBits σ m n counts) ls.length) (countHeader (counts ls.length))
  width : ∀ (ls : List (FlatStage LeafItem S)) (f : FlatStage LeafItem S) fs (d : Config w),
    bank (ls++f::fs) d.mem → padWidth f.item=widths ls.length
  widthNext : ∀ i< h, widths (i+1)=(counts i+2)*widths i
  countFit : ∀ i< h, counts i+2<2^w
  widthFit : ∀ i< h, widths (i+1)<2^w
  bitFit : startBit (countRecordBits σ m n counts) h<2^w
  arenaFit : base+startBit (countRecordBits σ m n counts) h/w<2^w

def textProtected (base j : ℕ) : Prop := (160≤ j ∧ j<230) ∨ (257≤ j ∧ j<408) ∨ (456≤ j ∧ j< base)

structure TextPassFrame {w : ℕ} (base : ℕ) (arena : Finset ℕ) (a b : Config w) : Prop where
  input : b.input=a.input
  output : b.output=a.output
  coins : b.coinPos=a.coinPos
  space : b.written⊆a.written∪arena
  caller : ∀ j,textProtected base j → b.mem j=a.mem j

def TextRowEvaluatorBetween {S : Type} {w : ℕ} (Q : Program) (ω : ℕ→BitVec w) (σ m n base h limit atPC endPC : ℕ)
    (counts widths : ℕ→ℕ) (bank target : TextBank S w) (arena : Finset ℕ)
    (ls : List (FlatStage LeafItem S)) (f : FlatStage LeafItem S) (fs : List (FlatStage LeafItem S))
    (x : Label) (tot : ℕ) : Prop := ∀ e : Config w,
    let i:=ls.length
    let c:=counts i
    let payload:=startBit (countRecordBits σ m n counts) i+(countHeader c).length
    let depth:=Nat.clog 2 (c+2)
    let start:=payload+2*countHashBits σ m i c+2*levelBits σ m i+(3*depth+1)
    e.pc=atPC → ls.length+(f::fs).length=h → bank (ls++f::fs) e.mem →
    Coded σ m i x → TextParsedRow σ m i c base payload (packedLabelWord w σ m i x) e.mem →
    PadParameters w (kCnt σ m) base start (slotBits (kCnt σ m) n) depth e →
    (e.mem 33).toNat=c+2 → (e.mem 230).toNat=tot → (e.mem 231).toNat=widths i →
    (e.mem 232).toNat=limit → tot≤ limit →
    let child:=f.update f.state x
    ∃ d, Reach Q ω e d ∧ d.pc=endPC ∧ target (ls++{f with state:=child.1}::fs) d.mem ∧
      (d.mem 230).toNat=min limit (tot+child.2.1*widths i) ∧ d.mem 22=bitWord w child.2.2.isSome ∧
      (∀ y,child.2.2=some y → d.mem 37=packedLabelWord w σ m (i+1) y ∧
        d.mem 44=bitWord w (alphaOf y) ∧ Coded σ m (i+1) y) ∧
      (∀ j, (j=232 ∨ 235≤ j) → j≤256 → d.mem j=e.mem j) ∧ TextPassFrame base arena e d

end ExactPatternStream.MachineProof
end

/- Stage.TextPassForwardStep -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof PackedRAM CounterProof SoundProof OnlineReport

structure ForwardLive {w : ℕ} (σ m n base h limit : ℕ) (counts widths : ℕ→ℕ)
    (i : ℕ) (carry : Option Label) (total : ℕ) (z : Config w) : Prop where
  constants : TextScanConstants σ m n base h z.mem
  cursor : TextScanPointer σ m i (startBit (countRecordBits σ m n counts) i) (widths i) z.mem
  label : TextCarry σ m i carry z.mem
  amount : (z.mem 230).toNat=total
  limitWord : (z.mem 232).toNat=limit

end ExactPatternStream.MachineProof
end

/- Stage.TextPassForwardRun -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof PackedRAM CounterProof SoundProof OnlineReport

inductive TextVisit {S : Type} (limit : ℕ) (initial : List (FlatStage LeafItem S)) (input : Label) :
    List (FlatStage LeafItem S) → List (FlatStage LeafItem S) → Option Label → ℕ → Prop where
  | start : TextVisit limit initial input [] initial (some input) 0
  | next {ls f fs x tot} (step : TextVisit limit initial input ls (f::fs) (some x) tot) :
      TextVisit limit initial input (ls++[{f with state:=(f.update f.state x).1}]) fs (f.update f.state x).2.2
        (min limit (tot+(f.update f.state x).2.1*padWidth f.item))

end ExactPatternStream.MachineProof
end

/- Stage.TextPassRegisters -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks OnlineReport

def lemma92TextPassRegisters_savedReporterRegs : List ℕ := [1,2,3,4,5,6,8,16,17,18,19,20,26,27,32]

def saveTextReporter : List Assignment :=
  lemma92TextPassRegisters_savedReporterRegs.map (fun i=>⟨.or,256+i,i,i⟩) ++
    [⟨.sub,230,8,8⟩,⟨.or,232,19,19⟩]

def restoreTextReporter : List Assignment :=
  lemma92TextPassRegisters_savedReporterRegs.map (fun i=>⟨.or,i,256+i,256+i⟩)

structure SavedTextReporter {w p c : ℕ} (a : ZMod p) (pat : ℕ×ZMod p) (u : Label)
    (r : BareLatch p c) (symbol countdown : BitVec w) (z : Config w) : Prop where
  memory : ReporterMemory a pat u r (fun i=> z.mem (256+i))
  terminalWord : z.mem 257=symbol
  duplicate : z.mem 258=symbol
  clock : z.mem 288=countdown

end ExactPatternStream.MachineProof
end

/- Stage.TextPassEntry -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof PackedRAM CounterProof SoundProof OnlineReport

def textCursorStart : List Assignment :=
  [⟨.or,231,237,237⟩,⟨.sub,236,237,237⟩,⟨.or,240,236,236⟩,
   ⟨.or,242,0,0⟩,⟨.or,243,7,7⟩,⟨.sub,234,236,237⟩,
   ⟨.or,253,250,250⟩,⟨.or,254,251,251⟩]

def textCopyCarry : List Assignment := [⟨.or,0,242,242⟩,⟨.or,7,243,243⟩]

def countedTextBody (entry : ℕ) (row : ℕ→Program) :=
  saveTextReporter.map Assignment.instr ++ textCursorStart.map Assignment.instr ++
  textForwardCode (entry+25) row ++ textCopyCarry.map Assignment.instr ++ restoreTextReporter.map Assignment.instr

structure CountedTextAt (Q : Program) (entry : ℕ) (row : ℕ→Program) : Prop where
  save : ∀ j< saveTextReporter.length,Q[entry+j]?=saveTextReporter[j]?.map Assignment.instr
  init : ∀ j< textCursorStart.length,Q[entry+17+j]?=textCursorStart[j]?.map Assignment.instr
  loop : TextForwardAt Q (entry+25) row
  carry : ∀ j< textCopyCarry.length,Q[textForwardStop (entry+25) row+j]?=textCopyCarry[j]?.map Assignment.instr
  restore : ∀ j< restoreTextReporter.length,Q[textForwardStop (entry+25) row+2+j]?=restoreTextReporter[j]?.map Assignment.instr

end ExactPatternStream.MachineProof
end

/- Stage.TextPassFinish -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks OnlineReport ImplementationProof

def lemma92TextPassFinish_topOps := triggerOps ++ doneReportOps

def packetBranch (entry : ℕ) := entry+1+(reporterPaddingCode (entry+1)).length
def packetEnd (entry : ℕ) := packetBranch entry+2+lemma92TextPassFinish_topOps.length

def packetFinishCode (entry : ℕ) : Program :=
  [.bor 29 230 230] ++ reporterPaddingCode (entry+1) ++
    [.bltz 234 (packetBranch entry+2),.jmp (packetEnd entry)] ++ lemma92TextPassFinish_topOps.map Assignment.instr

def packetFinishCells := insert 29 (reporterPaddingFootprint ∪ reporterDoneCells)

end ExactPatternStream.MachineProof
end

/- Stage.FlatText -/
section
namespace ExactPatternStream.ImplementationProof
open Dispatch OnlineReport

noncomputable def trainedLane {σ m : ℕ} (n : ℕ) (s : Seeds σ m) (j : ℕ) (d : TextLayer) :
    FlatStage LeafItem LaneMemory :=
  let e:=canonicalParent σ m d.i d.c n d.u d.v
  let init:=e.init (levelSeed s d.i ((d.c+2)*levelBits σ m d.i))
  let finish q:=let z:=e.out q; Label.node z.1 z.2.1 z.2.2
  laneStage d.u d.v (.marker d.i) d.c (.padding d.w) init e.step finish
    (packLane (triggerStart d.c (decide (j=0))) (d.c+1) init)

noncomputable def lanes {σ : ℕ} (P : List (Fin σ)) (s : Seeds σ P.length) (n : ℕ) :
    ℕ→List (FlatStage LeafItem LaneMemory)
  | 0 => []
  | j+1 => lanes P s n j++[trainedLane n s j (textLayer (lvl (seededBuild P [] s) j))]

end ExactPatternStream.ImplementationProof
end

/- Stage.CallbackStateType -/
section
namespace ExactPatternStream.ImplementationProof

abbrev LocalSpace (c : ℕ) (D : Type) := (TriggerState c × Fin (c+2)) × Fin (c+2) × D × Bool

end ExactPatternStream.ImplementationProof
end

/- Stage.StreamHandlers -/
section
namespace ExactPatternStream.Dispatch

variable {S T R A B C : Type}

def Streams (h : Handler S A B) (start : S) (spec : List A → List B) : Prop :=
  ∀ (R : Type) (sink : R → B → R) (acc : R) (es : List A),
    (h.feed sink start acc es).2=(spec es).foldl sink acc

def Handler.mapOut (h : Handler S A B) (f : B → C) : Handler S A C where
  push sink s acc a := h.push (fun r x=> sink r (f x)) s acc a

def pairedInput (first second : A → B) : Handler Unit A B where
  push sink _ acc x := ((),sink (sink acc (first x)) (second x))

end ExactPatternStream.Dispatch
end

/- Stage.EventLevelHandlers -/
section
namespace ExactPatternStream.ImplementationProof
open Dispatch

variable {I A B D R : Type}

def markersTo (sink : R → LevelEvent I (Label×Bool) → R) (item : I) (marker : Label) :
    ℕ → R → R
  | 0, acc => acc
  | n+1, acc => markersTo sink item marker n (sink (sink acc (.leaf item)) (.done (marker,decide (n=0))))

def padHandler (u v marker : Label) (c : ℕ) (item : I) :
    Handler (TriggerState c × Fin (c+2)) (LevelEvent I Label) (LevelEvent I (Label×Bool)) where
  push sink st acc e :=
    match e with
    | .leaf x => (st,sink acc (.leaf x))
    | .done a =>
      let hit := triggerHit u v c st.1 a
      let state := padNext u v c st a
      if hit then (state,markersTo sink item marker st.2.val (sink acc (.done (a,decide (st.2.val=0)))))
      else (state,sink acc (.done (a,false)))

end ExactPatternStream.ImplementationProof
end

/- Stage.BoundedLevelHandler -/
section
namespace ExactPatternStream.ImplementationProof
open Dispatch

variable {I A B D R : Type}

def boundedGroupHandler (c : ℕ) (init : D) (step : D→A→D) (finish : D→B) :
    Handler (Fin (c+2) × D) (LevelEvent I A) (LevelEvent I B) where
  push sink st acc e :=
    match e with
    | .leaf x => (st,sink acc (.leaf x))
    | .done a =>
      if st.1.val=0 then ((⟨c+1,by omega⟩,init),sink acc (.done (finish (step st.2 a))))
      else ((⟨st.1.val-1,by have := st.1.isLt; omega⟩,step st.2 a),acc)

def boundedLevel (u v marker : Label) (c : ℕ) (item : I)
    (init : D) (step : D → Label → D) (finish : D → B) :
    Handler (LocalSpace c D) (LevelEvent I Label) (LevelEvent I (B×Bool)) :=
  (padHandler u v marker c item).thenDo
    (boundedGroupHandler c (init,false) (groupBitStep step) (fun d=>(finish d.1,d.2)))

def boundedStart (c : ℕ) (first : Bool) (init : D) : LocalSpace c D :=
  ((triggerStart c first,padResidue c (-1)),⟨c+1,by omega⟩,init,false)

end ExactPatternStream.ImplementationProof
end

/- Stage.CallbackCascade -/
section
namespace ExactPatternStream.ImplementationProof
open Dispatch OnlineReport

structure StreamProgram (A B : Type) where
  State : Type
  start : State
  handler : Handler State A B

def StreamProgram.follow {A B C : Type} (h : StreamProgram A B) (k : StreamProgram B C) :
    StreamProgram A C := ⟨h.State×k.State,(h.start,k.start),h.handler.thenDo k.handler⟩

def rawProgram (σ : ℕ) : StreamProgram (Fin σ) TextEvent :=
  ⟨Unit,(),pairedInput (fun a=>.leaf (.one (.sym a.val))) (fun a=>.done (.raw a.val))⟩

noncomputable def textLayerProgram {σ m : ℕ} (n : ℕ) (s : Seeds σ m) (j : ℕ) (d : TextLayer) :
    StreamProgram TextEvent TextEvent := by
  classical
  let e:=canonicalParent σ m d.i d.c n d.u d.v
  let seed:=levelSeed s d.i ((d.c+2)*levelBits σ m d.i)
  let fin:=fun st=> let z:=e.out st; Label.node z.1 z.2.1 z.2.2
  exact ⟨_,boundedStart d.c (decide (j=0)) (e.init seed),
    (boundedLevel d.u d.v (.marker d.i) d.c (.padding d.w : LeafItem) (e.init seed) e.step fin).mapOut
      (LevelEvent.mapDone Prod.fst)⟩

noncomputable def directText {σ : ℕ} (P : List (Fin σ)) (s : Seeds σ P.length) (n : ℕ) :
    ℕ → StreamProgram (Fin σ) TextEvent
  | 0 => rawProgram σ
  | j+1 => (directText P s n j).follow (textLayerProgram n s j (textLayer (lvl (seededBuild P [] s) j)))

end ExactPatternStream.ImplementationProof
end

/- Stage.CallbackPackets -/
section
namespace ExactPatternStream.ImplementationProof
open Dispatch OnlineReport

variable {S T A B C : Type}

def NeutralLeafEvent : LevelEvent LeafItem A → Prop
  | .done _ | .leaf (.padding _) => True
  | .leaf (.one _) => False

abbrev NeutralTextEvent := @NeutralLeafEvent Label

def lemma92CallbackPackets_Passes (f : S → LevelEvent LeafItem A → S × List (LevelEvent LeafItem B)) : Prop :=
  (∀ s x, f s (.leaf x)=(s,[.leaf x])) ∧
  ∀ s x, NeutralLeafEvent x → ∀ y∈(f s x).2, NeutralLeafEvent y

def lemma92CallbackPackets_chain (f : S → A → S × List B) (g : T → B → T × List C) :
    S×T → A → (S×T) × List C := fun st x =>
  let p:=f st.1 x
  let t:=events g st.2 p.2
  ((p.1,t.1),t.2)

def lemma92CallbackPackets_padOne (u v marker : Label) (c w : ℕ) (st : TriggerState c × Fin (c+2)) :
    LevelEvent LeafItem Label → (TriggerState c × Fin (c+2)) × List (LevelEvent LeafItem (Label×Bool))
  | .leaf x => (st,[.leaf x])
  | .done a => (padNext u v c st a,padPacket (.padding w) marker a (triggerHit u v c st.1 a) st.2.val)

def lemma92CallbackPackets_groupOne {D : Type} (c : ℕ) (init : D) (step : D→A→D) (finish : D→B)
    (st : Fin (c+2) × D) : LevelEvent LeafItem A → (Fin (c+2) × D) × List (LevelEvent LeafItem B)
  | .leaf x => (st,[.leaf x])
  | .done a =>
    if st.1.val=0 then ((⟨c+1,by omega⟩,init),[.done (finish (step st.2 a))])
    else ((⟨st.1.val-1,by have := st.1.isLt; omega⟩,step st.2 a),[])

def RawFirst {σ : ℕ} (f : S → Fin σ → S × List TextEvent) : Prop :=
  ∀ st a, ∃ tail, (f st a).2=.leaf (.one (.sym a.val))::tail ∧ ∀ x∈tail, NeutralTextEvent x

end ExactPatternStream.ImplementationProof
end

/- Stage.OnlineMatcher -/
section
namespace ExactPatternStream.ImplementationProof
open SoundProof CompletenessProof OnlineReport

def reportFrozen {p : ℕ} (a : ZMod p) (h : ℕ) (f : FrozenLevel p) (es : List TextEvent) : List ℕ :=
  beginEvents a f.residual f.runLabel f.count (triggerStart f.count (decide (h=0))) 0 es

noncomputable def matcherPulses {σ p : ℕ} (P : List (Fin σ)) (s : Seeds σ P.length)
    (a : ZMod p) (n : ℕ) (es : List TextEvent) : List ℕ :=
  let B:=seededBuild P [] s
  let h:=topIndex B
  reportFrozen a h (freezeLevel a (lvl B h)) (textCascade P s n es h)

end ExactPatternStream.ImplementationProof
end

/- Stage.OnlineReportDeadline -/
section
namespace ExactPatternStream.OnlineReport
open ImplementationProof

def eventRaw : LevelEvent LeafItem Label → ℕ
  | .leaf i => itemRaw i
  | .done _ => 0

end ExactPatternStream.OnlineReport
end

/- Stage.OnlineOutputs -/
section
namespace ExactPatternStream.ImplementationProof
open Dispatch OnlineReport

def lemma92OnlineOutputs_NextRaw (es : List TextEvent) :=
  es=[] ∨ ∃ v rest,es=.leaf (.one (.sym v))::rest

noncomputable def boundaryBit {p σ : ℕ} (P : List (Fin σ)) (s : Seeds σ P.length)
    (a : ZMod p) (n : ℕ) (seen : List (Fin σ)) : Bool :=
  let B:=seededBuild P [] s
  let j:=topIndex B
  let f:=freezeLevel a (lvl B j)
  let d:=directText P s n j
  let r:=triggerStart f.count (decide (j=0))
  (d.handler.feed (latchStep a f.residual f.runLabel) d.start
    (latchInit f.residual f.runLabel r 0) seen).2.hit

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainedMatcher -/
section
namespace ExactPatternStream.ImplementationProof
open Dispatch OnlineReport

noncomputable def compileLayers {σ m : ℕ} (s : Seeds σ m) (n : ℕ) (layers : List TextLayer) :
    List (FlatStage LeafItem LaneMemory) :=
  layers.zipIdx.map fun row => trainedLane n s row.2 row.1

noncomputable def learnedBit {σ m p : ℕ} (s : Seeds σ m) (a : ZMod p) (n : ℕ)
    (pat : LearnedPattern p) (input : List (Fin σ)) : Bool :=
  let fs:=compileLayers s n pat.layers
  let r:=triggerStart pat.count (decide (pat.layers.length=0))
  let sink:=latchStep a pat.residual pat.symbol (c:=pat.count)
  let init:=latchInit pat.residual pat.symbol r 0
  let out:=input.foldl (fun q x =>
    sweep sink q.1 (some (.raw x.val)) (sink q.2 (.leaf (.one (.sym x.val))))) (fs,init)
  out.2.hit

end ExactPatternStream.ImplementationProof
end

/- Stage.BareTrainedMatcher -/
section
namespace ExactPatternStream.ImplementationProof
open Dispatch OnlineReport

noncomputable def bareTrainedBit {σ m p : ℕ} (s : Seeds σ m) (a : ZMod p) (n : ℕ)
    (pat : LearnedPattern p) (input : List (Fin σ)) : Bool :=
  let stages := compileLayers s n pat.layers
  let run := triggerStart pat.count (decide (pat.layers.length = 0))
  let sink := bareStep a pat.residual pat.symbol (c := pat.count)
  let init := bareInit pat.residual pat.symbol run
  let out := input.foldl (fun q x =>
    sweep sink q.1 (some (.raw x.val)) (sink q.2 (.leaf (.one (.sym x.val))))) (stages,init)
  out.2.hit

end ExactPatternStream.ImplementationProof
end

/- Stage.TextPassDeadlines -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport Dispatch

noncomputable def packetTextBit {σ m p : ℕ} (s : Seeds σ m) (a : ZMod p) (n : ℕ)
    (pat : LearnedPattern p) (pre : List (Fin σ)) : Bool :=
  let init := bareInit pat.residual pat.symbol (triggerStart pat.count (decide (pat.layers.length=0)))
  ((pre.foldl (packetTextTick a pat.residual pat.symbol)
    (compileLayers s n pat.layers,init)).2).hit

end ExactPatternStream.ImplementationProof
end

/- Stage.TextPassOnInput -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof OnlineReport Dispatch

def PacketLaneStep {σ w p c : ℕ} {S : Type} (Q : Program) (ω : ℕ→BitVec w)
    (start finish : ℕ) (a : ZMod p) (pat : ℕ×ZMod p) (u : Label)
    (terminal : BitVec w) (arena : Finset ℕ)
    (old next : List (FlatStage LeafItem S) → (ℕ→BitVec w) → Prop)
    (x : Fin σ) (fs : List (FlatStage LeafItem S)) (r : BareLatch p c) : Prop :=
  ∀ z : Config w,
    z.pc=start → (z.mem 0).toNat=x.val → z.mem 7=bitWord w (alphaOf (.raw x.val)) →
    z.mem 1=terminal → z.mem 2=z.mem 1 → old fs z.mem → ReporterMemory a pat u r z.mem →
    let packet:=textPacket pat.1 fs (some (.raw x.val)) 0
    ∃ e, Reach Q ω z e ∧ e.pc=finish ∧ e.input=z.input ∧ e.output=z.output ∧
      e.coinPos=z.coinPos ∧ e.written⊆z.written∪arena ∧ e.mem 32=z.mem 32 ∧
      ReporterMemory a pat u r e.mem ∧ (e.mem 230).toNat=packet.2.1 ∧
      (e.mem 234).msb=packet.2.2.isSome ∧ e.mem 2=e.mem 1 ∧
      (∀ y, packet.2.2=some y → (e.mem 0=e.mem 1 ↔ y=u)) ∧
      (∀ y, packet.2.2=some y → e.mem 7=bitWord w (alphaOf y)) ∧ e.mem 1=terminal ∧
      next packet.1 e.mem

end ExactPatternStream.MachineProof
end

/- Stage.TextPassBody -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof PackedRAM CounterProof SoundProof OnlineReport

def TextReadyBank {S : Type} {w : ℕ} (bank : TextBank S w) (σ m n base h : ℕ) : TextBank S w :=
  fun fs mem => bank fs mem ∧ TextScanConstants σ m n base h mem

end ExactPatternStream.MachineProof
end

/- Stage.TextLaneResetHeap -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof PackedRAM HashProof CounterProof

def textResetPayload (w σ m i c : ℕ) (old : List Bool) : List Bool :=
  let h:=countHashBits σ m i c
  let u:=levelBits σ m i
  let g:=Nat.clog 2 (c+2)
  let ctl:=2*h+2*u
  List.ofFn fun k : Fin old.length =>
    if ctl≤ k.val ∧ k.val< ctl+(3*g+1) then
      (sweepControlWord w g 0 (decide (i=0)) (c+1)).getLsbD (k.val-ctl)
    else if (h≤ k.val ∧ k.val<2*h) ∨ ctl+(3*g+1)≤ k.val then false
    else old[k.val]?.getD false

end ExactPatternStream.MachineProof
end

/- Stage.TextLaneResetScan -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks PackedRAM HashProof CounterProof ImplementationProof

def resetAtHeaderCode (e : ℕ) : Program :=
  scanCountCode.map (offsetInstr e) ++ (resetLayoutOps.map Assignment.instr ++ resetTextRecordCode (e+52))

structure TextResetScanRegs {w : ℕ} (a : Config w) (σ m n i base off : ℕ) : Prop where
  pointer : (a.mem 1).toNat=off
  word : (a.mem 2).toNat=w
  heap : (a.mem 3).toNat=base
  index : (a.mem 14).toNat=i
  scale : a.mem 34=BitVec.ofNat w (340*hashB σ m)
  root : a.mem 35=BitVec.ofNat w (if i=0 then bigL σ m else 0)
  label : a.mem 36=BitVec.ofNat w (levelBits σ m i)
  slot : a.mem 37=BitVec.ofNat w (slotBits (kCnt σ m) n)

end ExactPatternStream.MachineProof
end

/- Stage.TextLaneStackControl -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks PackedRAM CounterProof ImplementationProof

def textResetTest : List Assignment := [⟨.one,8,0,0⟩,⟨.sub,56,55,8⟩]
def textResetNext : List Assignment :=
  [⟨.or,1,50,50⟩,⟨.or,2,44,44⟩,⟨.or,3,45,45⟩,⟨.one,8,0,0⟩,
   ⟨.add,14,48,8⟩,⟨.sub,35,8,8⟩,⟨.or,36,53,53⟩,⟨.or,55,56,56⟩]

def resetTextStackCode (e : ℕ) : Program :=
  textResetTest.map Assignment.instr ++ ([.bltz 56 (e+192)] ++
    (resetAtHeaderCode (e+3) ++ (textResetNext.map Assignment.instr ++ [.jmp e])))

structure ResetStackAt (Q : Program) (e : ℕ) : Prop where
  test : ∀ k<2,Q[e+k]?=textResetTest[k]?.map Assignment.instr
  branch : Q[e+2]?=some (.bltz 56 (e+192))
  row : ∀ k<180,Q[e+3+k]?=(resetAtHeaderCode (e+3))[k]?
  advance : ∀ k<8,Q[e+183+k]?=textResetNext[k]?.map Assignment.instr
  back : Q[e+191]?=some (.jmp e)

end ExactPatternStream.MachineProof
end

/- Stage.TextLaneStackReset -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof PackedRAM CounterProof

def resetRowsFrom (w σ m height lo : ℕ) (counts : ℕ→ℕ) (payload : ℕ→List Bool) (j : ℕ) :=
  if lo≤ j ∧ j< height then textResetPayload w σ m j (counts j) (payload j) else payload j

end ExactPatternStream.MachineProof
end

/- Stage.TextPassPacked -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof PackedRAM CounterProof SoundProof OnlineReport

def textBitsAt {w : ℕ} (mem : ℕ→BitVec w) (base start : ℕ) (bits : List Bool) : Prop :=
  ∀ i< bits.length,readBit mem base (start+i)=bits[i]?.getD false

structure TextPackedRow {S : Type} {w : ℕ} (σ m n base : ℕ) (counts widths : ℕ→ℕ)
    (meaning : ℕ→FlatStage LeafItem S→List Bool→Prop) (i : ℕ) (f : FlatStage LeafItem S)
    (mem : ℕ→BitVec w) : Prop where
  width : padWidth f.item=widths i
  header : textBitsAt mem base (startBit (countRecordBits σ m n counts) i) (countHeader (counts i))
  payload : ∃ bits, bits.length=countPayloadBits σ m n i (counts i) ∧ meaning i f bits ∧
    textBitsAt mem base (startBit (countRecordBits σ m n counts) i+(countHeader (counts i)).length) bits

def TextPackedRows {S : Type} {w : ℕ} (σ m n base h : ℕ) (counts widths : ℕ→ℕ)
    (meaning : ℕ→FlatStage LeafItem S→List Bool→Prop) : TextBank S w := fun fs mem =>
  fs.length=h ∧ ∀ i f,fs[i]?=some f → TextPackedRow σ m n base counts widths meaning i f mem

end ExactPatternStream.MachineProof
end

/- Stage.TextPassRowAdapter -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof PackedRAM CounterProof SoundProof OnlineReport

structure TextChildRecordResult {S : Type} {w : ℕ} (σ m n base index count : ℕ)
    (meaning : ℕ→FlatStage LeafItem S→List Bool→Prop) (f : FlatStage LeafItem S) (x : Label)
    (start : ℕ) (arena : Finset ℕ) (a d : Config w) : Prop where
  record : let out:=f.update f.state x
    ∃ bytes,bytes.length=countPayloadBits σ m n index count ∧ meaning index {f with state:=out.1} bytes ∧
      HeaderImage d base start bytes ∧
      ∀ j,j< start ∨ start+bytes.length≤ j → readBit d.mem base j=readBit a.mem base j
  padding : (d.mem 21).toNat=(f.update f.state x).2.1
  parent : d.mem 22=bitWord w (f.update f.state x).2.2.isSome
  label : ∀ y,(f.update f.state x).2.2=some y →
    d.mem 37=packedLabelWord w σ m (index+1) y ∧ d.mem 44=bitWord w (alphaOf y) ∧ Coded σ m (index+1) y
  constants : ∀ j,230≤ j → j≠233 → j≠234 → j≤256 → d.mem j=a.mem j
  frame : TextPassFrame base arena a d

end ExactPatternStream.MachineProof
end

/- Stage.TextPassMixed -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof PackedRAM CounterProof SoundProof OnlineReport

abbrev TextRowMeaning (S : Type) := ℕ→FlatStage LeafItem S→List Bool→Prop

def mixedTextMeaning {S : Type} (before after : TextRowMeaning S) (cut : ℕ) : TextRowMeaning S :=
  fun j => if j< cut then after j else before j

end ExactPatternStream.MachineProof
end

/- Stage.TextPhaseRegisters -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SeedRow

def phaseConstantOps : List Assignment :=
  [⟨.or,235,14,14⟩,⟨.one,237,0,0⟩,⟨.or,238,327,327⟩,⟨.or,239,328,328⟩,
   ⟨.or,244,331,331⟩,⟨.or,246,192,192⟩,⟨.or,247,171,171⟩,⟨.or,248,10,10⟩,
   ⟨.or,249,84,84⟩,⟨.or,251,12,12⟩,⟨.or,252,330,330⟩,⟨.or,256,5,5⟩,
   ⟨.add,250,75,75⟩,⟨.add,250,250,250⟩,⟨.add,250,250,250⟩,
   ⟨.add,51,237,237⟩,⟨.mul,51,51,51⟩,⟨.mul,52,51,51⟩,⟨.add,52,52,237⟩,
   ⟨.add,54,51,237⟩,⟨.mul,52,52,54⟩,⟨.mul,52,52,51⟩,⟨.mul,245,52,141⟩]

def phaseResetOps : List Assignment :=
  [⟨.xor,1,237,237⟩,⟨.or,2,238,238⟩,⟨.or,3,239,239⟩,⟨.xor,14,237,237⟩,
   ⟨.or,34,245,245⟩,⟨.or,35,250,250⟩,⟨.or,36,251,251⟩,⟨.or,37,244,244⟩,
   ⟨.or,53,252,252⟩,⟨.or,55,235,235⟩]

end ExactPatternStream.ImplementationProof
end

/- Stage.TerminalHandoffRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

def terminalHandoffOps : List Assignment :=
  [⟨.or,19,4,4⟩,⟨.or,20,5,5⟩,⟨.or,26,16,16⟩,⟨.or,27,17,17⟩,
   ⟨.sub,21,8,3⟩,⟨.mul,22,1,3⟩,⟨.mul,23,174,21⟩,⟨.or,1,22,23⟩,
   ⟨.mul,6,175,3⟩,⟨.or,6,6,21⟩,⟨.mul,3,2,3⟩,⟨.sub,21,8,8⟩] ++ eqOps 30 14 21

end ExactPatternStream.MachineProof
end

/- Stage.TerminalProbePrepare -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

def terminalProbePrepareOps : List Assignment :=
  [⟨.sub,21,8,8⟩] ++ eqOps 30 14 21 ++
  [⟨.sub,23,8,30⟩,⟨.sub,174,21,23⟩,⟨.and,175,1,8⟩,
   ⟨.mul,175,175,23⟩,⟨.or,175,175,30⟩]

end ExactPatternStream.MachineProof
end

/- Stage.TerminalReporterStart -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof OnlineReport

def terminalStartOps : List Assignment := terminalHandoffOps ++ reporterInitOps

structure TerminalProbeResult {w p : ℕ} (z : Config w) (a : ZMod p)
    (pat : ℕ × ZMod p) (symbol : Label) (count height : ℕ) (counting : Bool)
    (symbolWord : BitVec w) : Prop where
  mode : z.mem 3 = bitWord w counting
  selected : (if counting then z.mem 1 else z.mem 174) = symbolWord
  alpha : (if counting then z.mem 175 else 1) = bitWord w (alphaOf symbol)
  countWord : (if counting then z.mem 2 else 0) = BitVec.ofNat w count
  len : (z.mem 4).toNat = pat.1
  val : (z.mem 5).toNat = pat.2.val
  base : (z.mem 16).toNat = a.val
  prime : (z.mem 17).toNat = p
  unit : z.mem 8 = 1
  heightValue : (z.mem 14).toNat = height

end ExactPatternStream.MachineProof
end

/- Stage.TrainedTerminalHandoff -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks CompletenessProof SoundProof ImplementationProof OnlineReport

def trainedTerminalOps := terminalProbePrepareOps++terminalStartOps

end ExactPatternStream.MachineProof
end

/- Stage.TextPhaseLayout -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM SeedRow

def textPhasePrepCode (e : ℕ) : Program :=
  (copyBank 0 456 33).map Assignment.instr ++ (parameterLogCode (e+33) parameterAlphabetOps 12 ++
    (trainedCounterFieldOps.map Assignment.instr ++ (phaseConstantOps.map Assignment.instr ++ phaseResetOps.map Assignment.instr)))

def textPhaseCode (e read : ℕ) : Program :=
  textPhasePrepCode e ++ (resetTextStackCode (e+96) ++ ((copyBank 456 0 33).map Assignment.instr ++
    (trainedTerminalOps.map Assignment.instr ++ [.jmp read])))

structure TextPhaseAt (Q : Program) (e read : ℕ) : Prop where
  save : ∀ k<33,Q[e+k]?=(copyBank 0 456 33)[k]?.map Assignment.instr
  root : ParameterLogAt Q (e+33) parameterAlphabetOps 12
  count : ∀ k<17,Q[e+46+k]?=trainedCounterFieldOps[k]?.map Assignment.instr
  constants : ∀ k<23,Q[e+63+k]?=phaseConstantOps[k]?.map Assignment.instr
  reset : ∀ k<10,Q[e+86+k]?=phaseResetOps[k]?.map Assignment.instr
  loop : ResetStackAt Q (e+96)
  restore : ∀ k<33,Q[e+288+k]?=(copyBank 456 0 33)[k]?.map Assignment.instr
  terminal : ∀ k< trainedTerminalOps.length,Q[e+321+k]?=trainedTerminalOps[k]?.map Assignment.instr
  jump : Q[(e+321)+trainedTerminalOps.length]?=some (.jmp read)

def lemma92TextPhaseLayout_InCode (Q : Program) (e : ℕ) (xs : Program) := ∀ k< xs.length,Q[e+k]?=xs[k]?

end ExactPatternStream.ImplementationProof
end

/- Stage.TextPhasePrepare -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SeedRow

set_option maxRecDepth 7000

structure PhaseRegisterRun {w : ℕ} (Q : Program) (ω : ℕ→BitVec w) (a b : Config w) : Prop where
  reach : Reach Q ω a b
  input : b.input=a.input
  output : b.output=a.output
  coins : b.coinPos=a.coinPos
  writes : b.written⊆a.written∪Finset.range 512

end ExactPatternStream.ImplementationProof
end

/- Stage.TextPhaseHandoff -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof SeedRow OnlineReport CompletenessProof

structure TextPhaseReady {σ w p : ℕ} [NeZero p] (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (a : ZMod p) (payload : ℕ→List Bool) (z : Config w) : Prop where
  constants : TextScanConstants σ P.length T.length (promotionHeapBase w σ P.length)
    (topIndex (seededBuild P T seed)) z.mem
  rows : let B:=seededBuild P T seed
    let h:=topIndex B
    HeaderImage z (promotionHeapBase w σ P.length) 0 (countRecordHeap h (trainedCounts B)
      (resetRowsFrom w σ P.length h 0 (trainedCounts B) payload))
  sizes : let B:=seededBuild P T seed
    ∀ i< topIndex B,(payload i).length=countPayloadBits σ P.length T.length i (trainedCounts B i)
  reporter : let B:=seededBuild P T seed
    let h:=topIndex B
    let L:=lvl B h
    let pat:=fR a L.Res
    let u:=terminalSymbol L
    ReporterMemory a pat u (bareInit pat u (triggerStart L.c (decide (h=0)))) z.mem
  comparison : let B:=seededBuild P T seed
    let h:=topIndex B
    ∀ x,Coded σ P.length h x → (packedLabelWord w σ P.length h x=z.mem 1 ↔ x=terminalSymbol (lvl B h))
  duplicate : z.mem 2=z.mem 1
  clock : (z.mem 32).toNat=P.length-1

end ExactPatternStream.ImplementationProof
end

/- Stage.TextPassProgram -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof PackedRAM CounterProof SoundProof OnlineReport Dispatch

def countedTextProgram (pre post : Program) (row : ℕ→Program) : Program :=
  let entry:=(pre++textLeafInputCode).length
  let left:=pre++textLeafInputCode++countedTextBody entry row
  left++packetFinishCode left.length++(reporterEmitCode (packetEnd left.length) pre.length++post)

end ExactPatternStream.MachineProof
end

/- Stage.AlternateCountedProgram -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow MeasureTheory

def learnedPhaseAddress (sweep : Program) : ℕ:=(3312+sweep.length)+2858+4+200

def learnedReadAddress (sweep : Program) : ℕ:=
  learnedPhaseAddress sweep+(321+trainedTerminalOps.length+1)

def learnedTerminalProgram (sweep : Program) (row : ℕ→Program) : Program:=
  let phase:=learnedPhaseAddress sweep
  let read:=learnedReadAddress sweep
  let entry:=read+textLeafInputCode.length
  let body:=countedTextBody entry row
  let finish:=entry+body.length
  textPhaseCode phase read++(textLeafInputCode++(body++(packetFinishCode finish++reporterEmitCode (packetEnd finish) read)))

def countedPatternProgram (sweep : Program) (row : ℕ→Program) : Program:=
  completePatternProgram sweep (learnedTerminalProgram sweep row)

set_option maxRecDepth 8000
set_option maxHeartbeats 1400000

end ExactPatternStream.ImplementationProof
end

/- Stage.LargePatterns -/
section
namespace ExactPatternStream.MainProof
open ExactPatternStream MeasureTheory

def Guarantee (Q : DynBrooks.Program) (cw K σ : ℕ) (P T : List (Fin σ)) : Prop :=
    let m := P.length
    let n := T.length
    let w := cw * ell n
    let B : ℝ := (K : ℝ) * Real.logb 2 n * Real.logb 2 (Real.logb 2 n)
    (∀ (ω : ℕ → BitVec w) (t : ℕ),
      (spaceBits w (DynBrooks.run Q ω (startConfig w P T) t) : ℝ) ≤ B) ∧
    (∀ (ω : ℕ → BitVec w) (j : ℕ) (c : DynBrooks.Config w), j < m + n →
      streamState Q P T ω j = some c → ∀ t : ℕ,
        (spaceBits w (DynBrooks.run Q ω (DynBrooks.feed c [(streamWords P T).getD j 0]) t) : ℝ) ≤ B) ∧
    (∀ (ω : ℕ → BitVec w) (j : ℕ) (c : DynBrooks.Config w), j ≤ m + n →
      streamState Q P T ω j = some c → c.output.length = (j + 1) - 2 * m) ∧
    ProbAtLeast (DynBrooks.coinMeasure w)
      {ω | ∀ j ≤ m + n, (streamState Q P T ω j).isSome} 1 ∧
    (∀ (ω : ℕ → BitVec w) (i : ℕ) (c : DynBrooks.Config w), m ≤ i + 1 → i < n → EndsAt P T i →
      streamState Q P T ω (m + i + 1) = some c → c.output[i + 1 - m]? = some 1) ∧
    ProbAtLeast (DynBrooks.coinMeasure w)
      {ω | ∃ c, streamState Q P T ω (m + n) = some c ∧ c.output = truthList P T}
      (ENNReal.ofReal (1 - 1 / Real.logb 2 n))

def Implementation : Prop := ∀ k : ℕ, ∃ (Q : DynBrooks.Program) (cw K : ℕ) (pR : ℕ → ℕ → ℕ → Nat.Primes),
    ∀ (σ : ℕ) (P T : List (Fin σ)),
    1 ≤ P.length → P.length ≤ T.length → T.length ≤ 2 * P.length → 3 ≤ T.length →
    σ ≤ T.length ^ k →
    let m := P.length
    let n := T.length
    let w := cw * ell n
    let B : ℝ := (K : ℝ) * Real.logb 2 n * Real.logb 2 (Real.logb 2 n)
    let p : ℕ := pR n m σ
    2 ^ (4 * bigL σ m) < p ∧ Real.logb 2 p ≤ (K : ℝ) * Real.logb 2 n ∧
    (∀ (ω : ℕ → BitVec w) (t : ℕ),
      (spaceBits w (DynBrooks.run Q ω (startConfig w P T) t) : ℝ) ≤ B) ∧
    (∀ (ω : ℕ → BitVec w) (j : ℕ) (c : DynBrooks.Config w), j < m + n →
      streamState Q P T ω j = some c → ∀ t : ℕ,
        (spaceBits w (DynBrooks.run Q ω (DynBrooks.feed c [(streamWords P T).getD j 0]) t) : ℝ) ≤ B) ∧
    (∀ (ω : ℕ → BitVec w) (j : ℕ) (c : DynBrooks.Config w), j ≤ m + n →
      streamState Q P T ω j = some c → c.output.length = (j + 1) - 2 * m) ∧
    ProbAtLeast (DynBrooks.coinMeasure w)
      {ω | ∀ j ≤ m + n, (streamState Q P T ω j).isSome} 1 ∧
    ∃ Φ : (ℕ → BitVec w) → Seeds σ m × ZMod (pR n m σ : ℕ),
      (∀ E : Set (Seeds σ m × ZMod (pR n m σ : ℕ)), MeasurableSet (Φ ⁻¹' E) ∧
        DynBrooks.coinMeasure w (Φ ⁻¹' E) =
          ENNReal.ofReal (unifProb fun s => s ∈ E)) ∧
      (∀ (ω : ℕ → BitVec w) (c : DynBrooks.Config w), streamState Q P T ω (m + n) = some c →
        c.output = answersOf P T (seededMatch P T (Φ ω))) ∧
      ∀ (ω : ℕ → BitVec w) (j : ℕ) (c : DynBrooks.Config w), j ≤ m + n →
        streamState Q P T ω j = some c →
        ∃ s : Seeds σ m × ZMod (pR n m σ : ℕ), c.output <+: answersOf P T (seededMatch P T s)

end ExactPatternStream.MainProof
end

/- Stage.AlternatePublicOutcomes -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow MeasureTheory

def PublicHomogeneousWindows {σ w : ℕ} (P T : List (Fin σ)) (hm : 1≤ P.length) (Q : Program) (ω : Tape w) : Prop :=
  let m:=P.length
  let n:=T.length
  P=List.replicate m (P[0]'hm) → ∃ used,∀ i≤ n,∃ d,streamState Q P T ω (m+i)=some d ∧
    d.output.length=i+1-m ∧ (∀ r < i+1-m,d.output[r]?=some (if slice T r (r+m)=P then 1 else 0)) ∧
    d.coinPos=used ∧ d.written⊆Finset.range 512 ∧
    (i< n → ∀ t,(run Q ω (feed d [(streamWords P T).getD (m+i) 0]) t).written⊆Finset.range 512)

def PublicFinalChange {σ w pr : ℕ} [NeZero pr] (P T : List (Fin σ)) (hm : 1≤ P.length)
    (Q : Program) (readPC K : ℕ) (ω : Tape w) (s : Seeds σ P.length × ZMod pr) : Prop:=
  let m:=P.length
  let n:=T.length
  let head:=P[0]'hm
  let B:=seededBuild P T s.1
  let count:=(lvl B 0).c
  P≠List.replicate m head → P.findIdx (fun x=> decide (x≠head))+1=m →
    ∃ z row,streamState Q P T ω m=some z ∧ z.pc=readPC ∧ z.input=[] ∧ z.output=[] ∧
      topIndex B=1 ∧ TextPhaseReady P T s.1 s.2 (Function.update (fun _=>[]) 0 row) z ∧
      (∀ u< row.length,u< countHashBits σ m 0 count ∨ 2*countHashBits σ m 0 count≤ u →
        row[u]?.getD false=(promotionInitialRow (w:=w) P T s.1 0)[u]?.getD false) ∧
      PromotionRowCursor σ m pr ω s.2 1 z.coinPos ∧ z.written⊆trainedParentArena w σ m n B (topIndex B) ∧
      (spaceBits w z:ℝ)≤ K*Real.logb 2 n*Real.logb 2 (Real.logb 2 n)

set_option maxRecDepth 6500
set_option maxHeartbeats 1400000
attribute [local irreducible] DynBrooks.run publicPatternLoop

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainingPrefixSuffix -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport SoundProof CompletenessProof Dispatch MachineProof

def PatternSuffix {σ p : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length) (a : ZMod p)
    (j : ℕ) (state : TrainingState LaneMemory p) : Prop :=
  let B:=seededBuild P T seed
  match state with
  | .finished _ => False
  | .reading fs _ top =>
    let L:=lvl B top.index
    top.index≤ topIndex B ∧ top.width=L.w ∧ ∃ seen : TrainingEvents,
      patternTail L=seen++flatSequence fs (rawEvents (P.drop j)) ∧
      ∀ rest : TrainingEvents, discoverDigest a (.symbol (patternHead L)) (0,0) (seen++rest)=
        discoverDigest a top.probe top.digest rest

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternLastDispatch -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof SeedRow OnlineReport CompletenessProof
set_option maxRecDepth 6500

structure PatternLastData {σ w p : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length) (a : ZMod p)
    (c : Config w) (payload : ℕ→List Bool) (initial : ℕ→ℕ) : Prop where
  positive : 0< topIndex (seededBuild P T seed)
  storage : PatternPassStorage P T seed (topIndex (seededBuild P T seed)) c payload initial
  sink : let B:=seededBuild P T seed
    let h:=topIndex B
    let L:=lvl B h
    let q:=discoverDigest a (.symbol (patternHead L)) (0,0) (patternTail L)
    trainingProbeRep (packedLabelWord w σ P.length h) c q.1.1 ∧ (c.mem 4).toNat=q.1.2.1 ∧ (c.mem 5).toNat=q.1.2.2.val
  residual : (c.mem 16).toNat=a.val
  modulus : (c.mem 17).toNat=p
  unit : c.mem 8=1
  deadline : (c.mem 32).toNat=P.length-1

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainingPaddingTotal -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport SoundProof CompletenessProof Dispatch

def lemma92TrainingPaddingTotal_RowsArePadding {p : ℕ} : TrainingState LaneMemory p→Prop
  | .reading fs _ _ => PaddingRows fs
  | .finished _ => True

end ExactPatternStream.ImplementationProof
end

/- Stage.TextLanePrefix -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport SoundProof CompletenessProof Dispatch

noncomputable def publicTextPacketState {σ p : ℕ} (P T : List (Fin σ))
    (s : Seeds σ P.length) (a : ZMod p) (j : ℕ) :=
  let pat:=learnPattern s a T.length (rawEvents P)
  let initial:=bareInit pat.residual pat.symbol (triggerStart pat.count (decide (pat.layers.length=0)))
  (T.take j).foldl (packetTextTick a pat.residual pat.symbol) (compileLayers s T.length pat.layers,initial)

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternLastWindows -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof SeedRow OnlineReport Dispatch

structure CountedTextRowsAt {σ w : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (a : ZMod (residualPrime T.length P.length σ).val) (sweep : Program) (row : ℕ→Program)
    (ω : Tape w) (payload : ℕ→List Bool) (meaning : ℕ→TextRowMeaning LaneMemory) : Prop where
  fresh : let B:=seededBuild P T seed
    let h:=topIndex B
    ∀ j< h,meaning 0 j (trainedLane T.length seed j (textLayer (lvl B j)))
      ((resetRowsFrom w σ P.length h 0 (trainedCounts B) payload) j)
  skipped : let pat:=learnPattern seed a T.length (rawEvents P)
    ∀ i (hi : i< T.length) ls f rest tot,
      TextVisit pat.residual.1 (publicTextPacketState P T seed a i).1 (.raw T[i].val) ls (f::rest) none tot →
      ∀ j lane,(ls++f::rest)[j]?=some lane → ls.length≤ j → ∀ bits,meaning i j lane bits → meaning (i+1) j lane bits
  evaluate : let B:=seededBuild P T seed
    let h:=topIndex B
    let base:=promotionHeapBase w σ P.length
    let counts:=trainedCounts B
    let widths:=fun j=>(lvl B j).w
    let pos:=learnedReadAddress sweep+textLeafInputCode.length+25+82
    let Q:=countedPatternProgram sweep row
    let pat:=learnPattern seed a T.length (rawEvents P)
    let arena:=trainedParentArena w σ P.length T.length B h
    ∀ i (hi : i< T.length) ls f rest y tot,
      let mix:=mixedTextMeaning (meaning i) (meaning (i+1))
      TextVisit pat.residual.1 (publicTextPacketState P T seed a i).1 (.raw T[i].val) ls (f::rest) (some y) tot →
      TextRowEvaluatorBetween Q ω σ P.length T.length base h pat.residual.1 pos (pos+(row pos).length) counts widths
        (TextPackedRows σ P.length T.length base h counts widths (mix ls.length))
        (TextPackedRows σ P.length T.length base h counts widths (mix (ls.length+1))) arena ls f rest y tot

def CountedTextWindows {σ w : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (a : ZMod (residualPrime T.length P.length σ).val) (Q : Program) (ω : Tape w) (K coins : ℕ) : Prop :=
  let B:=seededBuild P T seed
  let arena:=trainedParentArena w σ P.length T.length B (topIndex B)
  let pat:=learnPattern seed a T.length (rawEvents P)
  ∀ i≤ T.length,∃ d,streamState Q P T ω (P.length+i)=some d ∧ d.output.length=i+1-P.length ∧
    (∀ j < i+1-P.length,d.output[j]?=some (packetTextBit seed a T.length pat (T.take (P.length+j))).toNat) ∧
    (i=T.length → d.output=answersOf P T (seededMatch P T (seed,a))) ∧ d.coinPos=coins ∧ d.written⊆arena ∧
    (i< T.length → ∀ t,let e:=run Q ω (feed d [(streamWords P T).getD (P.length+i) 0]) t
      e.written⊆arena ∧ (spaceBits w e:ℝ)≤ K*Real.logb 2 T.length*Real.logb 2 (Real.logb 2 T.length))

set_option maxRecDepth 7000
set_option maxHeartbeats 1200000

end ExactPatternStream.ImplementationProof
end

/- Stage.SoundEvents -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream

def LocalEvent (B : List Level) (τ : ℝ) := ∀ r : ℕ, 1≤ r → r≤ topIndex B →
  (∀ x∈(lvl B r).Ai ∩ (lvl B r).Wi τ, Implication20 (lvl B (r-1)) (lvl B r) x) ∧
    ((∃ j< r, (lvl B j).IsHeavy τ) → ∀ x∈(lvl B r).Ai, Implication20 (lvl B (r-1)) (lvl B r) x)

def ReverseStep (B : List Level) := ∀ i< topIndex B, ∀ y∈(lvl B (i+1)).Mi,
  Implication20 (lvl B i) (lvl B (i+1)) y →
  (∃ x∈(lvl B i).UT, (lvl B i).jump x=y) ∧ ∀ x∈(lvl B i).UT, (lvl B i).jump x=y →
    x∈(lvl B i).Mi ∧ (lvl B i).γ ((lvl B i).e x)=(lvl B (i+1)).γ ((lvl B (i+1)).e y)

def ResidualEvent {σ p : ℕ} (P T : List (Fin σ)) (s : Seeds σ P.length × ZMod p) :=
  let B:=seededBuild P T s.1
  let L:=lvl B (topIndex B)
  ∀ k≤ L.T.length, L.AT.getD k false=true →
    slice (labels L.T) k (k+L.c)=slice (labels L.P) 1 (L.c+1) →
    fR s.2 (L.scan k)=fR s.2 L.Res → L.scan k=L.Res

end ExactPatternStream.SoundProof
end

/- Stage.ConullSeed -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks MeasureTheory

def lemma92ConullSeed_prefixCylinder {w : ℕ} (N : ℕ) (v : Fin N→BitVec w) : Set (ℕ→BitVec w) :=
  {η | ∀ i : Fin N,η i=v i}

end ExactPatternStream.MachineProof
end

/- Stage.FinalImplementation -/
section
namespace ExactPatternStream.MainProof
open ExactPatternStream MeasureTheory

def FinalImplementation : Prop := ∀ k : ℕ, ∃ (Q : DynBrooks.Program) (cw K : ℕ) (pR : ℕ → ℕ → ℕ → Nat.Primes),
    ∀ (σ : ℕ) (P T : List (Fin σ)),
    1 ≤ P.length → P.length ≤ T.length → T.length ≤ 2 * P.length → 3 ≤ T.length →
    σ ≤ T.length ^ k →
    let m := P.length
    let n := T.length
    let w := cw * ell n
    let B : ℝ := (K : ℝ) * Real.logb 2 n * Real.logb 2 (Real.logb 2 n)
    let p : ℕ := pR n m σ
    2 ^ (4 * bigL σ m) < p ∧ Real.logb 2 p ≤ (K : ℝ) * Real.logb 2 n ∧
    (∀ (ω : ℕ → BitVec w) (t : ℕ),
      (spaceBits w (DynBrooks.run Q ω (startConfig w P T) t) : ℝ) ≤ B) ∧
    (∀ (ω : ℕ → BitVec w) (j : ℕ) (c : DynBrooks.Config w), j < m + n →
      streamState Q P T ω j = some c → ∀ t : ℕ,
        (spaceBits w (DynBrooks.run Q ω (DynBrooks.feed c [(streamWords P T).getD j 0]) t) : ℝ) ≤ B) ∧
    (∀ (ω : ℕ → BitVec w) (j : ℕ) (c : DynBrooks.Config w), j ≤ m + n →
      streamState Q P T ω j = some c → c.output.length = (j + 1) - 2 * m) ∧
    ProbAtLeast (DynBrooks.coinMeasure w)
      {ω | ∀ j ≤ m + n, (streamState Q P T ω j).isSome} 1 ∧
    ∃ Φ : (ℕ → BitVec w) → Seeds σ m × ZMod (pR n m σ : ℕ),
      (∀ E : Set (Seeds σ m × ZMod (pR n m σ : ℕ)), MeasurableSet (Φ ⁻¹' E) ∧
        DynBrooks.coinMeasure w (Φ ⁻¹' E) =
          ENNReal.ofReal (unifProb fun s => s ∈ E)) ∧
      (∀ (ω : ℕ → BitVec w) (c : DynBrooks.Config w), streamState Q P T ω (m + n) = some c →
        c.output = answersOf P T (seededMatch P T (Φ ω)))

end ExactPatternStream.MainProof
end

/- Stage.EndpointImplementation -/
section
namespace ExactPatternStream.MainProof
open DynBrooks MeasureTheory MachineProof

def EndpointImplementation : Prop := ∀ k : ℕ, ∃ (Q : Program) (cw K : ℕ)
    (pR : ℕ→ℕ→ℕ→Nat.Primes), ∀ (σ : ℕ) (P T : List (Fin σ)),
    1 ≤ P.length → P.length ≤ T.length → T.length ≤ 2*P.length → 3 ≤ T.length → σ ≤ T.length^k →
    let m:=P.length
    let n:=T.length
    let w:=cw*ell n
    let B:ℝ:=(K:ℝ)*Real.logb 2 n*Real.logb 2 (Real.logb 2 n)
    let p:ℕ:=pR n m σ
    2^(4*bigL σ m)< p ∧ Real.logb 2 p ≤ (K:ℝ)*Real.logb 2 n ∧
    ∃ (G : Set (ℕ→BitVec w)) (Φ : (ℕ→BitVec w)→Seeds σ m × ZMod p),
      MeasurableSet G ∧ coinMeasure w G=1 ∧
      (∀ E : Set (Seeds σ m × ZMod p), MeasurableSet (Φ ⁻¹' E) ∧
        coinMeasure w (Φ ⁻¹' E)=ENNReal.ofReal (unifProb fun s=> s∈E)) ∧
      (∀ ω∈G,∀ j ≤ m+n,∀ c,streamState Q P T ω j=some c → c.output.length=j+1-2*m) ∧
      ∀ ω∈G, ∃ d, streamState Q P T ω (m+n)=some d ∧ (spaceBits w d:ℝ) ≤ B ∧
        d.output=answersOf P T (seededMatch P T (Φ ω))

end ExactPatternStream.MainProof
end

/- Stage.CountedImplementation -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof SeedRow OnlineReport MeasureTheory MainProof
set_option maxRecDepth 7000
set_option maxHeartbeats 1500000

def CountedLearnedRows {σ w : ℕ} (P T : List (Fin σ)) (s : Seeds σ P.length × ZMod (residualPrime T.length P.length σ).val)
    (sweep : Program) (row : ℕ→Program) (ω : Tape w) : Prop :=
  let B:=seededBuild P T s.1
  let Q:=countedPatternProgram sweep row
  ∃ z payload meaning,streamState Q P T ω P.length=some z ∧ z.pc=learnedReadAddress sweep ∧ z.output=[] ∧
    z.written⊆trainedParentArena w σ P.length T.length B (topIndex B) ∧ TextPhaseReady P T s.1 s.2 payload z ∧
    CountedTextRowsAt P T s.1 s.2 sweep row ω payload meaning

structure CountedBranchRows {σ w : ℕ} (P T : List (Fin σ)) (hm : 1≤ P.length)
    (s : Seeds σ P.length × ZMod (residualPrime T.length P.length σ).val)
    (sweep : Program) (row : ℕ→Program) (ω : Tape w) : Prop where
  firstLast : let m:=P.length
    let head:=P[0]'hm
    let B:=seededBuild P T s.1
    let cap:=countHashBits σ m 0 (lvl B 0).c
    P≠List.replicate m head → P.findIdx (fun x=> decide (x≠head))+1=m →
    ∀ bits,topIndex B=1 → bits.length=countPayloadBits σ m T.length 0 (lvl B 0).c → (∀ u< bits.length,u< cap ∨ 2*cap≤ u →
      bits[u]?.getD false=(promotionInitialRow (w:=w) P T s.1 0)[u]?.getD false) →
    ∃ meaning,CountedTextRowsAt P T s.1 s.2 sweep row ω (Function.update (fun _=>[]) 0 bits) meaning
  later : let m:=P.length
    let head:=P[0]'hm
    let pr:=residualPrime T.length m σ
    letI : NeZero pr.val:=⟨pr.property.ne_zero⟩
    let Q:=countedPatternProgram sweep row
    let callback:=3312+sweep.length
    P≠List.replicate m head → P.findIdx (fun x=> decide (x≠head))+1< m →
    ∀ Kread Klock,PublicFirstPatternRead P T hm Q Kread ω s →
    PublicPrefixLockHandoff P T Q callback (callback+2858) Klock ω s → CountedLearnedRows P T s sweep row ω

def CountedRowsRealized : Prop := ∀ k : ℕ,∃ (sweep : Program) (row : ℕ→Program) (W : ℕ),∀ cw,W≤ cw →
  ∀ {σ : ℕ} (P T : List (Fin σ)) (hm : 1≤ P.length),P.length≤ T.length → T.length≤2*P.length →
  3≤ T.length → σ≤ T.length^k →
  let m:=P.length
  let n:=T.length
  let w:=cw*ell n
  let pr:=residualPrime n m σ
  letI : NeZero pr.val:=⟨pr.property.ne_zero⟩
  ∀ (hf : hashPrime (hashB σ m)≤2^w) (rf : pr.val≤2^w),
    ∀ᵐ ω ∂coinMeasure w,CountedBranchRows P T hm ((filledSeedDraw σ m pr.val w hf rf).run ω).1 sweep row ω

def lemma92CountedImplementation_CountedEndpoints {σ w : ℕ} (P T : List (Fin σ)) (s : Seeds σ P.length × ZMod (residualPrime T.length P.length σ).val)
    (Q : Program) (ω : Tape w) : Prop :=
  let B:=seededBuild P T s.1
  (∀ i≤ T.length,∃ d,streamState Q P T ω (P.length+i)=some d ∧ d.output.length=i+1-P.length) ∧
    ∃ d,streamState Q P T ω (P.length+T.length)=some d ∧ d.written⊆trainedParentArena w σ P.length T.length B (topIndex B) ∧
      d.output=answersOf P T (seededMatch P T s)

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassScanSetup -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport

def patternScanRowStart : List Assignment :=
  [⟨.or,235,14,14⟩,⟨.or,237,8,8⟩,⟨.or,238,327,327⟩,⟨.or,239,328,328⟩,
   ⟨.or,244,331,331⟩,⟨.or,246,192,192⟩,⟨.or,247,171,171⟩,⟨.or,250,339,339⟩,
   ⟨.or,251,337,337⟩,⟨.or,252,330,330⟩,⟨.or,253,339,339⟩,⟨.or,254,337,337⟩,
   ⟨.or,256,338,338⟩,⟨.xor,230,8,8⟩,⟨.or,231,8,8⟩,⟨.sub,234,230,8⟩,
   ⟨.shr,232,234,8⟩,⟨.or,236,230,230⟩,⟨.or,240,230,230⟩,⟨.or,242,0,0⟩,⟨.or,243,8,8⟩]

def patternScanScalars : List Assignment :=
  [⟨.add,248,8,8⟩,⟨.mul,245,248,248⟩,⟨.mul,255,245,245⟩,⟨.add,255,255,8⟩,
   ⟨.add,249,245,8⟩,⟨.mul,245,245,249⟩,⟨.mul,245,245,255⟩,⟨.mul,245,245,141⟩,
   ⟨.add,248,248,8⟩,⟨.sub,248,330,248⟩,⟨.sub,248,248,141⟩,⟨.sub,248,248,338⟩,
   ⟨.add,255,338,8⟩,⟨.shl,249,8,255⟩]

def patternScanSetup := patternScanRowStart++patternScanScalars

def patternScanSave := copyBank 0 368 19++
  [⟨.or,387,32,32⟩,⟨.or,388,75,75⟩,⟨.or,389,141,141⟩]
def patternScanRestore := copyBank 368 0 19++
  [⟨.or,32,387,387⟩,⟨.or,75,388,388⟩,⟨.or,141,389,389⟩]

set_option maxHeartbeats 1700000
set_option maxRecDepth 7500

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassPacket -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks Dispatch OnlineReport

def finishPatternPacket {p : ℕ} (a : ZMod p) (q : Probe) (d : ℕ×ZMod p) (x total : ℕ) : Option Label → ProbeAcc p
  | none => (q,appendItem a (appendItem a d (.one (.sym x))) (.padding total),false)
  | some z => let next:=probeRead q z; (next,(0,0),next.locked)

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassReceiver -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM OnlineReport

def patternReceiverCode (e phase : ℕ) : Program :=
  [.bltz 234 (e+20),.bor 19 230 230]++trainingLeafOps.map Assignment.instr++
  [trainingPaddingCapInstruction]++trainingPaddingKernel.map (offsetInstr (e+7))++
  [.jmp phase,.bor 0 242 242]

structure PatternReceiverAt (Q : Program) (e phase : ℕ) : Prop where
  branch : Q[e]?=some (.bltz 234 (e+20))
  total : Q[e+1]?=some (.bor 19 230 230)
  leaf : ∀ i< trainingLeafOps.length,Q[e+2+i]?=trainingLeafOps[i]?.map Assignment.instr
  cap : Q[e+6]?=some trainingPaddingCapInstruction
  pad : AtBoundary Q trainingPaddingKernel (e+6+1) trainingPaddingKernel.length
  phaseJump : Q[e+19]?=some (.jmp phase)
  child : Q[e+20]?=some (.bor 0 242 242)

def patternReceiverCells : Finset ℕ := {0,4,5,19,20,21,22,23}

set_option maxHeartbeats 1100000
set_option maxRecDepth 5000

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassScanProgram -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport

def patternScanEntry (e : ℕ) := e+patternScanSave.length+patternScanSetup.length
def patternScanReceiver (e : ℕ) (row : ℕ→Program) :=
  textForwardStop (patternScanEntry e) row+patternScanRestore.length

def patternSweepProgram (e : ℕ) (row : ℕ→Program) : Program :=
  let scan:=patternScanEntry e
  let recv:=patternScanReceiver e row
  patternScanSave.map Assignment.instr++patternScanSetup.map Assignment.instr++
    textForwardCode scan row++patternScanRestore.map Assignment.instr++patternReceiverCode recv (recv+21+2858)

structure PatternSweepAt (Q : Program) (e : ℕ) (row : ℕ→Program) : Prop where
  save : ∀ i< patternScanSave.length,Q[e+i]?=patternScanSave[i]?.map Assignment.instr
  setup : ∀ i< patternScanSetup.length,Q[e+patternScanSave.length+i]?=patternScanSetup[i]?.map Assignment.instr
  scan : TextForwardAt Q (patternScanEntry e) row
  restore : ∀ i< patternScanRestore.length,Q[textForwardStop (patternScanEntry e) row+i]?=patternScanRestore[i]?.map Assignment.instr
  recv : PatternReceiverAt Q (patternScanReceiver e row) (patternScanReceiver e row+21+2858)

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassScanFrame -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM

def patternSavedField (i : ℕ) : Prop := i < 19 ∨ i=32 ∨ i=75 ∨ i=141
def patternSavedSlot (i : ℕ) := if i < 19 then 368+i else if i=32 then 387 else if i=75 then 388 else 389

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassHeapBank -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport

structure PatternHeapContents {σ w : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length) (h : ℕ)
    (payload : ℕ→List Bool) (mem : ℕ→BitVec w) : Prop where
  sizes : ∀ i < h,(payload i).length=countPayloadBits σ P.length T.length i (trainedCounts (seededBuild P T seed) i)
  image : HeaderImage {(initConfig w []) with mem:=mem} (promotionHeapBase w σ P.length) 0
    (countRecordHeap h (trainedCounts (seededBuild P T seed)) payload)
  fresh : ∀ u,trainedHeapBits σ P.length T.length (seededBuild P T seed) h≤ u →
    readBit mem (promotionHeapBase w σ P.length) u=false


end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassPackedRows -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport

def PatternPackedRows {S : Type} {σ w : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (h : ℕ) (meaning : ℕ→FlatStage LeafItem S→List Bool→Prop) : TextBank S w := fun fs mem=>
  let B:=seededBuild P T seed
  let base:=promotionHeapBase w σ P.length
  TextPackedRows σ P.length T.length base h (trainedCounts B) (fun i=>(lvl B i).w) meaning fs mem ∧
  ∀ bit,trainedHeapBits σ P.length T.length B h≤ bit → readBit mem base bit=false

end ExactPatternStream.ImplementationProof
end

/- Stage.AlternatePatternInvariant -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow

set_option maxRecDepth 6500
set_option maxHeartbeats 1500000

noncomputable def publicPatternState {σ p : ℕ} (P T : List (Fin σ)) (s : Seeds σ P.length) (a : ZMod p) (j : ℕ) :=
  ((P.take j).map Fin.val).foldl (trainingTick (canonicalRowInstaller s T.length) a)
    (.reading [] [] ⟨P.length+2,0,1,.symbol .guard,(0,0)⟩)

def PatternRowFields {σ : ℕ} (P T : List (Fin σ)) (s : Seeds σ P.length)
    (meaning : TextRowMeaning LaneMemory) (fs : PatternBank LaneMemory) (payload : ℕ→List Bool) : Prop :=
  ∀ i f,fs[i]?=some f → padWidth f.item=(lvl (seededBuild P T s) i).w ∧ meaning i f (payload i)

def PatternBornRow {σ w : ℕ} (P T : List (Fin σ)) (s : Seeds σ P.length)
    (meaning : TextRowMeaning LaneMemory) (j : ℕ) : Prop :=
    let L:=lvl (seededBuild P T s) j
    let cap:=countHashBits σ P.length j L.c
    ∀ row : List Bool,row.length=countPayloadBits σ P.length T.length j L.c →
    (∀ u< row.length,u< cap ∨ 2*cap≤ u → row[u]?.getD false=(promotionInitialRow (w:=w) P T s j)[u]?.getD false) →
    meaning j ((canonicalRowInstaller s T.length) (hierarchyRow L)).1 row

structure PatternReadRegisters {σ w p : ℕ} (P : List (Fin σ)) (a : ZMod p) (top : TopRegisters p)
    (c : Config w) : Prop where
  sink : TrainingSinkRep (packedLabelWord w σ P.length top.index) (top.probe,top.digest,false) c
  width : c.mem 13=BitVec.ofNat w top.width
  fuel : c.mem 15=BitVec.ofNat w top.fuel
  unit : c.mem 8=1
  residual : (c.mem 16).toNat=a.val
  modulus : (c.mem 17).toNat=p
  deadline : (c.mem 32).toNat=P.length-1

def PatternPrefixCore {σ w p : ℕ} [NeZero p] (P T : List (Fin σ)) (s : Seeds σ P.length)
    (a : ZMod p) (ω : Tape w) (meaning : TextRowMeaning LaneMemory) (j : ℕ) (c : Config w) : Prop :=
  ∃ fs rows top payload initial,publicPatternState P T s a j=.reading fs rows top ∧
    0< top.index ∧ PatternReadRegisters P a top c ∧ PatternPassStorage P T s top.index c payload initial ∧
    PromotionRowCursor σ P.length p ω a top.index c.coinPos ∧
    PatternRowFields P T s meaning fs payload ∧ c.written⊆trainedParentArena w σ P.length T.length (seededBuild P T s) top.index

end ExactPatternStream.ImplementationProof
end

/- Stage.AlternatePatternStep -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000
attribute [local irreducible] DynBrooks.run

structure PatternChildKernels {σ w p : ℕ} (P T : List (Fin σ)) (s : Seeds σ P.length) (a : ZMod p)
    (ω : Tape w) (Q : Program) (row : ℕ→Program) (meaning : ℕ→TextRowMeaning LaneMemory) : Prop where
  stopped : ∀ j (hj : j< P.length) (fs : PatternBank LaneMemory) (rows : List LearnedRow) (top : TopRegisters p),
    publicPatternState P T s a j=.reading fs rows top → ∀ ls stage rest tot,
    TextVisit ((2^w-1)/2) fs (.raw P[j].val) ls (stage::rest) none tot →
    ∀ i f,(ls++stage::rest)[i]?=some f → ls.length ≤ i → ∀ bits,meaning j i f bits → meaning (j+1) i f bits
  evaluator : ∀ j (hj : j< P.length) (fs : PatternBank LaneMemory) (rows : List LearnedRow) (top : TopRegisters p),
    publicPatternState P T s a j=.reading fs rows top →
    ∀ ls stage rest x tot,TextVisit ((2^w-1)/2) fs (.raw P[j].val) ls (stage::rest) (some x) tot →
      let B:=seededBuild P T s
      let pc:=patternScanEntry 3312+82
      let bank:=fun cut=> PatternPackedRows (w:=w) P T s top.index (mixedTextMeaning (meaning j) (meaning (j+1)) cut)
      TextRowEvaluatorBetween Q ω σ P.length T.length (promotionHeapBase w σ P.length) top.index ((2^w-1)/2)
        pc (pc+(row pc).length) (trainedCounts B) (fun i=>(lvl B i).w) (bank ls.length) (bank (ls.length+1))
        (trainedParentArena w σ P.length T.length B top.index) ls stage rest x tot
  birth : ∀ j (hj : j< P.length) (fs : PatternBank LaneMemory) (rows : List LearnedRow) (top : TopRegisters p),
    publicPatternState P T s a j=.reading fs rows top → (trainSweep a fs top.probe top.digest P[j].val).2.2.2=true →
    PatternBornRow (w:=w) P T s (meaning (j+1)) top.index

structure PatternWordSites (Q : Program) (row : ℕ→Program) : Prop where
  read : ∀ i< trainingInputCode.length,Q[3310+i]?=trainingInputCode[i]?
  sweep : PatternSweepAt Q 3312 row
  done : ∀ i< trainingDoneOps.length,Q[patternScanReceiver 3312 row+21+i]?=trainingDoneOps[i]?.map Assignment.instr
  route : ∀ i<3,Q[patternScanReceiver 3312 row+21+trainingDoneOps.length+i]?=
    (trainingLockCode (patternScanReceiver 3312 row+21+2858) (patternScanReceiver 3312 row+21+19))[i]?

def PatternWordResult {σ w p : ℕ} [NeZero p] (P T : List (Fin σ)) (s : Seeds σ P.length) (a : ZMod p)
    (ω : Tape w) (Q : Program) (row : ℕ→Program) (meaning : TextRowMeaning LaneMemory) (j : ℕ) (c : Config w) : Prop :=
  ∃ z,Reach Q ω (feed c [(streamWords P T).getD j 0]) z ∧ z.pc=patternScanReceiver 3312 row+21+2858 ∧
    z.input=[] ∧ z.output=c.output ∧ z.mem 172=c.mem 172 ∧ PatternPrefixCore P T s a ω meaning (j+1) z

end ExactPatternStream.ImplementationProof
end

/- Stage.AlternatePatternInduction -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow

set_option maxRecDepth 7000
set_option maxHeartbeats 2200000
attribute [local irreducible] publicPatternLoop DynBrooks.run

def CountedLearnedExit {σ w p : ℕ} [NeZero p] (P T : List (Fin σ)) (s : Seeds σ P.length)
    (a : ZMod p) (ω : Tape w) (Q : Program) (read : ℕ) (meaning : TextRowMeaning LaneMemory) : Prop :=
  ∃ z payload fs rows top,streamState Q P T ω P.length=some z ∧ z.pc=read ∧ z.input=[] ∧ z.output=[] ∧
    z.written⊆trainedParentArena w σ P.length T.length (seededBuild P T s) (topIndex (seededBuild P T s)) ∧
    TextPhaseReady P T s a payload z ∧ publicPatternState P T s a P.length=.reading fs rows top ∧
    PatternRowFields P T s meaning fs payload

def CountedLivePrefix {σ w p : ℕ} [NeZero p] (P T : List (Fin σ)) (s : Seeds σ P.length)
    (a : ZMod p) (ω : Tape w) (Q : Program) (meaning : ℕ→TextRowMeaning LaneMemory) (j : ℕ) : Prop :=
  ∃ c,streamState Q P T ω j=some c ∧ c.pc=3310 ∧ c.input=[] ∧ c.output=[] ∧
    (c.mem 172).toNat=P.length-j ∧ PatternPrefixCore P T s a ω (meaning j) j c

end ExactPatternStream.ImplementationProof
end

/- Stage.PublicRowHistory -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport SoundProof CompletenessProof Dispatch

def advanceRow {I S : Type} (f : FlatStage I S) : Option Label→FlatStage I S
  | none => f
  | some x => {f with state:=(f.update f.state x).1}

def rowBankRun {σ S : Type} (encode : σ→ℕ) (fs : PatternBank S) (xs : List σ) : PatternBank S :=
  xs.foldl (fun bank x=>(packetSweep bank (some (.raw (encode x)))).1) fs

end ExactPatternStream.ImplementationProof
end

/- Stage.TextChildHistory -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport SoundProof CompletenessProof Dispatch

noncomputable def textChildHistory {σ : ℕ} (P T : List (Fin σ)) (s : Seeds σ P.length) (i j : ℕ) : List Label :=
  (flatSequence (lanes P s T.length i) (rawEvents (T.take j))).filterMap LevelEvent.done?

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternChildHistory -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport SoundProof CompletenessProof Dispatch MachineProof

def patternUnreadLabels {σ : ℕ} (P : List (Fin σ)) (bank : PatternBank LaneMemory) (i j : ℕ) :=
  (flatSequence (bank.take i) (rawEvents (P.drop j))).filterMap LevelEvent.done?

def patternChildOrdinal {σ : ℕ} (P : List (Fin σ)) (L : Level) (bank : PatternBank LaneMemory) (i j : ℕ) :=
  L.P.length-(patternUnreadLabels P bank i j).length

end ExactPatternStream.ImplementationProof
end

/- Stage.ParentLabelEmit -/
section
namespace ExactPatternStream.MachineProof
open SoundProof CounterProof DynBrooks

def parentPublishOps : List Assignment :=
  [⟨.one,14,0,0⟩,⟨.sub,16,7,14⟩,⟨.mod,10,16,23⟩,⟨.div,11,16,23⟩,
   ⟨.mul,37,41,23⟩,⟨.add,37,37,10⟩,⟨.shl,37,37,38⟩,⟨.add,37,37,11⟩,
   ⟨.add,37,37,37⟩,⟨.add,37,37,44⟩]

end ExactPatternStream.MachineProof
end

/- Stage.CounterRecordAlphaField -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks GroupReader

def counterAlphaFlags (q : AlphaState) (done spare : Bool) (j : Fin 5) : Bool :=
  match j.val with
  | 0 => q.isSome
  | 1 => (q.getD (false,false)).1
  | 2 => alphaOut q
  | 3 => done
  | _ => spare

def counterAlphaOps : List Assignment :=
  [⟨.and,8,5,2⟩, ⟨.or,8,8,3⟩, ⟨.and,6,4,8⟩,
   ⟨.and,8,5,1⟩, ⟨.and,8,4,8⟩, ⟨.one,9,0,0⟩, ⟨.xor,9,9,4⟩,
   ⟨.and,9,9,0⟩, ⟨.or,5,8,9⟩, ⟨.one,4,0,0⟩]

end ExactPatternStream.MachineProof
end

/- Stage.CounterPackedAlphaInput -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks SoundProof PackedRAM GroupReader

def packedAlphaInputOps : List Assignment :=
  [⟨.one,8,0,0⟩] ++ eqOps 1 37 44 ++ eqOps 2 37 45 ++
  [⟨.xor,7,8,8⟩] ++ eqOps 7 40 7 ++
  [⟨.sub,9,46,8⟩, ⟨.shl,9,8,9⟩, ⟨.add,10,39,8⟩,
   ⟨.sub,10,10,9⟩, ⟨.mul,10,10,7⟩, ⟨.add,10,10,9⟩] ++
  eqOps 3 37 10 ++
  [⟨.and,0,37,8⟩, ⟨.sub,9,8,3⟩, ⟨.sub,9,9,0⟩,
   ⟨.mul,9,9,7⟩, ⟨.add,0,9,0⟩]

def lemma92CounterPackedAlphaInput_alphaSelect {w : ℕ} (b x y : BitVec w) := (x-y)*b+y

end ExactPatternStream.MachineProof
end

/- Stage.StackChildPush -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM

def stackChildOps (mant expo : ℕ) : List Assignment :=
  [⟨.mul,32,23,expo⟩,⟨.add,32,32,mant⟩,⟨.one,14,0,0⟩,⟨.add,32,32,14⟩]

def stackChildCode (entry ret mant expo : ℕ) : Program :=
  (stackChildOps mant expo).map Assignment.instr ++ (stackPushOps 32 30 31).map Assignment.instr ++
    counterStackCode (entry+11) ret

end ExactPatternStream.CounterProof
end

/- Stage.CounterArrivalCall -/
section
namespace ExactPatternStream.ImplementationProof
open CounterProof CompletenessProof DynBrooks MachineProof PackedRAM

def ArrivalBitFrame {w : ℕ} (a b : Config w) (base off last width : ℕ) : Prop :=
  (∀ j,j< off ∨ last+width≤ j → readBit b.mem base j=readBit a.mem base j) ∧
  ∀ i∈({23,25,26,27,28}:Finset ℕ),b.mem i=a.mem i

def ArrivalCounterCall {σ w : ℕ} (base off ret mant expo : ℕ)
    (P T : List (Fin σ)) (seed : Seeds σ P.length) (j : ℕ) (pre post : Program)
    (tape : ℕ→BitVec w) (framed : Bool := false) : Prop :=
    let Q := pre++stackChildCode pre.length ret mant expo++post
    let L := lvl (seededBuild P T seed) j
    let g := L.c+2
    let depth := Nat.clog 2 g
    let n := T.length
    let k := kCnt σ P.length
    let width := slotBits k n
    let last := off+depth*width
    ∀ (S : List ParseTree) (A : List Bool), (S=L.P ∧ A=L.AP) ∨ (S=L.T ∧ A=L.AT) →
      let Z := payload S A L.i L.w L.u L.c L.v
      ∀ (r : ℕ) (hr : r< Z.length),
      let i := r%g
      let xs := payloadCounterInputs σ P.length L S A (r/g)
      let z := cntOf σ P.length (Z[r]'hr).2.label
      let state := fun l : ℕ => (xs.take l).foldl (slotsRead k n) (emptySlotStack k n depth)
      ∀ c : Config w, c.pc=pre.length → (c.mem mant).toNat=z.1 → (c.mem expo).toNat=z.2 →
        PadParameters w k base off width depth c →
        SlotsAt c.mem base off width ((state i).1++[(state i).2]) →
        width+1≤ w → n<2^w → 2*depth<2^w → last<2^w → base+last/w+1<2^w →
        ∃ t : ℕ, let d : Config w := run Q tape c t
          d.pc=ret ∧ SlotsAt d.mem base off width ((state (i+1)).1++[(state (i+1)).2]) ∧
          d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
          (if framed then ArrivalBitFrame c d base off last width ∧
            (∀ x∉insert 32 (stackSpan w base off last), d.mem x=c.mem x)
           else (∀ x∉insert 32 (stackSpan w base off last), d.mem x=c.mem x)) ∧
          ∀ (s : ℕ) (_ : s≤ t),
            (run Q tape c s).written⊆c.written∪insert 32 (stackSpan w base off last)

end ExactPatternStream.ImplementationProof
end

/- Stage.StackRootLabelDecode -/
section
namespace ExactPatternStream.MachineProof
open SoundProof DynBrooks

def rootCounterOps : List Assignment :=
  [⟨.one,14,0,0⟩,⟨.div,10,37,39⟩,⟨.add,10,10,14⟩,⟨.div,10,14,10⟩,⟨.xor,11,14,14⟩]

end ExactPatternStream.MachineProof
end

/- Stage.StackCallbackDecode -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks SoundProof

def callbackCounterOps (level : ℕ) : List Assignment :=
  if level=0 then rootCounterOps else positiveCounterOps

def counterDecodeCells : Finset ℕ := {10,11,14,15,16}

end ExactPatternStream.MachineProof
end

/- Stage.CounterDispatchDecode -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks PackedRAM SoundProof

def counterDispatchCode (entry : ℕ) : Program :=
  [.one 14,.sub 15 40 14,.bltz 15 (entry+10)] ++ positiveCounterOps.map Assignment.instr ++
    [.jmp (entry+15)] ++ rootCounterOps.map Assignment.instr

end ExactPatternStream.MachineProof
end

/- Stage.CounterPackedArrival -/
section
namespace ExactPatternStream.ImplementationProof
open CounterProof CompletenessProof SoundProof DynBrooks MachineProof PackedRAM

def PackedArrivalSpec {σ : ℕ} (w base off ret : ℕ) (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (j : ℕ) (pre post : Program) (tape : ℕ→BitVec w) (framed : Bool := false) : Prop :=
    let L := lvl (seededBuild P T seed) j
    let decoder := counterDispatchCode pre.length
    let prePush := pre++decoder
    let Q := prePush++stackChildCode prePush.length ret 10 11++post
    let g := L.c+2
    let depth := Nat.clog 2 g
    let n := T.length
    let k := kCnt σ P.length
    let width := slotBits k n
    let last := off+depth*width
    ∀ (S : List ParseTree) (A : List Bool), (S=L.P ∧ A=L.AP) ∨ (S=L.T ∧ A=L.AT) →
      let Z := payload S A L.i L.w L.u L.c L.v
      ∀ r, (hr : r< Z.length) →
      let i := r%g
      let xs := payloadCounterInputs σ P.length L S A (r/g)
      let state := fun l => (xs.take l).foldl (slotsRead k n) (emptySlotStack k n depth)
      ∀ c : Config w, c.pc=pre.length → c.mem 37=packedLabelWord w σ P.length L.i (Z[r]'hr).2.label →
        (c.mem 38).toNat=expBits σ P.length → (c.mem 39).toNat=σ → (c.mem 40).toNat=L.i →
        levelBits σ P.length L.i≤ w → 4*P.length<2^w →
        PadParameters w k base off width depth c → SlotsAt c.mem base off width ((state i).1++[(state i).2]) →
        width+1≤ w → n<2^w → 2*depth<2^w → last<2^w → base+last/w+1<2^w →
        ∃ t, let d := run Q tape c t
          d.pc=ret ∧ SlotsAt d.mem base off width ((state (i+1)).1++[(state (i+1)).2]) ∧
          d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
          (if framed then ArrivalBitFrame c d base off last width ∧
            (∀ x∉insert 32 (stackSpan w base off last), d.mem x=c.mem x)
           else (∀ x∉insert 32 (stackSpan w base off last), d.mem x=c.mem x)) ∧
          ∀ s≤ t, (run Q tape c s).written⊆c.written∪insert 32 (stackSpan w base off last)

end ExactPatternStream.ImplementationProof
end

/- Stage.EmittedPackedAlpha -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof SoundProof GroupReader CompletenessProof PackedRAM

def counterChildLabels (L : Level) (S : List ParseTree) (A : List Bool) (q : ℕ) :=
  let Z := payload S A L.i L.w L.u L.c L.v
  (slice Z (q*(L.c+2)) ((q+1)*(L.c+2))).map fun p => p.2.label

end ExactPatternStream.ImplementationProof
end

/- Stage.TextPassCanonicalLane -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport SoundProof CompletenessProof Dispatch

noncomputable def unfinishedLane {σ m : ℕ} (s : Seeds σ m) (n : ℕ) (L : Level)
    (q : TriggerState L.c) (rem : Fin (L.c+2)) (seen : List Label) : FlatStage LeafItem LaneMemory :=
  let e:=canonicalParent σ m L.i L.c n L.u L.v
  let init:=e.init (levelSeed s L.i ((L.c+2)*levelBits σ m L.i))
  let finish work:=let z:=e.out work;Label.node z.1 z.2.1 z.2.2
  laneStage L.u L.v (.marker L.i) L.c (.padding L.w) init e.step finish (packLane q rem.val (seen.foldl e.step init))

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternCanonicalLane -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport SoundProof CompletenessProof Dispatch

noncomputable def startedPatternLane {σ m : ℕ} (s : Seeds σ m) (n : ℕ) (L : Level) :=
  unfinishedLane s n L (triggerStart L.c false) (padResidue L.c (-1)) []

end ExactPatternStream.ImplementationProof
end

/- Stage.ProjectionDormantRecords -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

def DormantProjectionAt {w : Nat} (c : Config w) (d b base jobs frames : Nat) (s : ProjectionParserWords) : Prop :=
  ∃ old : Config w,SavedProjectionAt old d b base jobs frames s ∧
    ∀ j,frames ≤ j → j < jobs+(d+1)*(4*hashQ b+2) → readBit c.mem base j=readBit old.mem base j

end ExactPatternStream.HashProof
end

/- Stage.LongChildProjection -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM ImplementationProof SoundProof

noncomputable def childProjectionDepth (σ m i c : ℕ) :=
  hashRounds ((c+2)*levelBits σ m i) (hashB σ m)

def childProjectionFrames (σ m i c start : ℕ) := start+countHashBits σ m i c

noncomputable def childProjectionJobs (σ m i c start : ℕ) :=
  let q:=hashQ (hashB σ m)
  childProjectionFrames σ m i c start+(childProjectionDepth σ m i c*(4*q+2)+4*q)

noncomputable def childProjectionEnd (σ m i c start : ℕ) :=
  childProjectionJobs σ m i c start+(childProjectionDepth σ m i c+1)*(4*hashQ (hashB σ m)+2)

noncomputable def childProjectionState (σ m i c : ℕ) (seeds : List (ℕ×ℕ)) (xs : List Label) :=
  (keyOf σ m i xs).foldl (projectionParserStep (hashB σ m) (childProjectionDepth σ m i c))
    ((0,0),initWords seeds)

abbrev ParkedChild {w : ℕ} (a : Config w) (σ m i c base start : ℕ) (seeds : List (ℕ×ℕ)) (xs : List Label) :=
  DormantProjectionAt a (childProjectionDepth σ m i c) (hashB σ m) base
    (childProjectionJobs σ m i c start) (childProjectionFrames σ m i c start) (childProjectionState σ m i c seeds xs)

noncomputable abbrev childProjectionCells (w σ m i c base start : ℕ) :=
  countedGroupCells w (hashB σ m) base (childProjectionJobs σ m i c start)
    (childProjectionFrames σ m i c start) (childProjectionDepth σ m i c)

structure LongChildArgs {w : ℕ} (a : Config w) (σ m i c base start : ℕ) (x : Label) : Prop where
  ptr : a.mem 1=BitVec.ofNat w start
  word : (a.mem 2).toNat=w
  heap : (a.mem 3).toNat=base
  depth : a.mem 10=BitVec.ofNat w (Nat.clog 2 (c+2))
  count : a.mem 12=BitVec.ofNat w c
  prime : (a.mem 32).toNat=hashPrime (hashB σ m)
  scale : a.mem 34=BitVec.ofNat w (340*hashB σ m)
  root : a.mem 35=BitVec.ofNat w (if i=0 then bigL σ m else 0)
  wid : (a.mem 36).toNat=levelBits σ m i
  label : a.mem 37=packedLabelWord w σ m i x

structure ChildProjectionFits (w σ m i c base start : ℕ) : Prop where
  alphabet : 1≤ σ
  fit : levelBits σ m i≤ w
  work : childProjectionDepth σ m i c*(4*hashQ (hashB σ m)+2)+4*hashQ (hashB σ m)≤ countHashBits σ m i c
  key : 2*((c+2)*levelBits σ m i+hashB σ m+4)<2^w
  endFit : start+countHashBits σ m i c+countHashBits σ m i c<2^w
  limits : ProjectionLimits w (childProjectionDepth σ m i c) (hashB σ m) base
    (childProjectionJobs σ m i c start) (childProjectionFrames σ m i c start)

def childProjectionCode (entry : ℕ) :=
  scannedCallbackCode entry ++ projectionCallbackContinueCode (entry+66)

end ExactPatternStream.HashProof
end

/- Stage.LongChildCall -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM ImplementationProof SoundProof
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

def childBankCopy (src dst : ℕ) := (copyBank src dst 48).map Assignment.instr

def protectedChildCode (bank entry : ℕ) :=
  childBankCopy 0 bank ++ childProjectionCode (entry+48) ++ childBankCopy bank 0

end ExactPatternStream.HashProof
end

/- Stage.LongChildCounter -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof SoundProof CompletenessProof

set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

def longChildCounterCode (save entry : ℕ) : Program :=
  protectedChildCode save entry ++ counterDispatchCode (entry+576) ++
    stackChildCode (entry+591) (entry+715) 10 11 ++ childBankCopy save 0

def LongChildCounterResult {w : ℕ} (Q : Program) (ω : ℕ→BitVec w) (a : Config w)
    (σ m i c base start entry save stack last width : ℕ) (seeds : List (ℕ×ℕ))
    (following : List Label) (slotsNext : List ℕ) : Prop :=
        ∃ (t : ℕ),let z : Config w:=run Q ω a t
          z.pc=entry+763 ∧ ParkedChild z σ m i c base start seeds following ∧
          SlotsAt z.mem base stack width slotsNext ∧
          z.input=a.input ∧ z.output=a.output ∧ z.coinPos=a.coinPos ∧
          (∀ l<48,z.mem l=a.mem l) ∧ (∀ l<48,z.mem (save+l)=a.mem l) ∧
          (∀ l,60≤ l → l< base → (l< save ∨ save+48≤ l) → z.mem l=a.mem l) ∧
          (∀ bit,(bit< childProjectionFrames σ m i c start ∨ childProjectionEnd σ m i c start≤ bit) →
            (bit< stack ∨ last+width≤ bit) → readBit z.mem base bit=readBit a.mem base bit) ∧
          ∀ u≤ t,(run Q ω a u).written⊆a.written∪
            ((Finset.Ico save (save+48)∪childProjectionCells w σ m i c base start)∪insert 32 (stackSpan w base stack last))

end ExactPatternStream.ImplementationProof
end

/- Stage.CounterLoadTrained -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM HashProof ImplementationProof

def saveTrainedFirstOps : List Assignment :=
  [⟨.or,44,7,7⟩,⟨.or,46,4,4⟩,⟨.add,1,1,4⟩]

def loadTrainedCode : Program :=
  getFieldCode ++ saveTrainedFirstOps.map Assignment.instr ++ getFieldCode ++ [.bor 45 7 7]

end ExactPatternStream.CounterProof
end

/- Stage.CounterTrainedAddress -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM HashProof ImplementationProof

def trainedAddressOps : List Assignment :=
  [⟨.add,9,10,10⟩, ⟨.add,9,9,10⟩, ⟨.add,9,9,35⟩,
   ⟨.mul,9,34,9⟩, ⟨.add,1,1,9⟩, ⟨.or,4,36,36⟩]

end ExactPatternStream.CounterProof
end

/- Stage.CounterReadTrainedRecord -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM HashProof ImplementationProof SoundProof

def trainedRecordCode : Program := trainedAddressOps.map Assignment.instr ++ loadTrainedCode

end ExactPatternStream.CounterProof
end

/- Stage.CounterAlphaFooter -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks PackedRAM GroupReader CounterProof

def alphaFooterDigit (q : AlphaState) (done spare : Bool) :=
  (counterAlphaFlags q done spare 0).toNat +
  2*((counterAlphaFlags q done spare 1).toNat +
  2*((counterAlphaFlags q done spare 2).toNat + 2*(done.toNat + 2*spare.toNat)))

def unpackAlphaOps : List Assignment :=
  [⟨.or,47,7,7⟩,⟨.one,8,0,0⟩,⟨.and,4,7,8⟩,⟨.shr,5,7,8⟩,⟨.and,5,5,8⟩]

def repackAlphaOps : List Assignment :=
  [⟨.one,8,0,0⟩,⟨.add,9,8,8⟩,⟨.add,9,9,8⟩,⟨.shr,15,47,9⟩,
   ⟨.add,15,15,15⟩,⟨.add,15,15,6⟩,⟨.add,15,15,15⟩,
   ⟨.add,15,15,5⟩,⟨.add,15,15,15⟩,⟨.add,15,15,4⟩]

end ExactPatternStream.MachineProof
end

/- Stage.CounterAlphaFooterAddress -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks GroupReader PackedRAM CounterProof

def alphaFooterAddressOps : List Assignment :=
  [⟨.one,8,0,0⟩,⟨.add,1,31,8⟩,⟨.mul,1,1,27⟩,⟨.add,1,1,30⟩,
   ⟨.or,2,25,25⟩,⟨.or,3,26,26⟩,⟨.add,4,8,8⟩,⟨.add,4,4,4⟩,⟨.add,4,4,8⟩]

end ExactPatternStream.MachineProof
end

/- Stage.CounterAlphaFooterRead -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks GroupReader PackedRAM CounterProof HashProof

def alphaFooterReadCode : Program :=
  alphaFooterAddressOps.map Assignment.instr ++ getFieldCode ++ unpackAlphaOps.map Assignment.instr

end ExactPatternStream.MachineProof
end

/- Stage.CounterAlphaFooterWrite -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks GroupReader PackedRAM CounterProof HashProof

def alphaFooterWriteCode : Program :=
  repackAlphaOps.map Assignment.instr ++ alphaFooterAddressOps.map Assignment.instr ++ putFieldCode

end ExactPatternStream.MachineProof
end

/- Stage.CounterAlphaRecordUpdate -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks GroupReader PackedRAM CounterProof HashProof SoundProof

def alphaRecordCode : Program :=
  alphaFooterReadCode ++ (packedAlphaInputOps++counterAlphaOps).map Assignment.instr ++ [.bor 44 6 6] ++ alphaFooterWriteCode

end ExactPatternStream.MachineProof
end

/- Stage.CounterAlphaPayload -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM HashProof GroupReader ImplementationProof SoundProof

def alphaPayloadCode : Program := trainedRecordCode++alphaRecordCode

end ExactPatternStream.CounterProof
end

/- Stage.AlphaHashGuard -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM HashProof GroupReader ImplementationProof SoundProof

def lemma92AlphaHashGuard_hashPairCopy (d e x y : ℕ) : List Assignment :=
  [⟨.or,d,x,x⟩,⟨.or,e,y,y⟩]

def hashGuardedAlphaCode : Program :=
  (lemma92AlphaHashGuard_hashPairCopy 17 18 7 8).map Assignment.instr ++ alphaPayloadCode ++
    (lemma92AlphaHashGuard_hashPairCopy 7 8 17 18).map Assignment.instr

end ExactPatternStream.CounterProof
end

/- Stage.ShortArrivalKey -/
section
namespace ExactPatternStream.ImplementationProof
open CounterProof CompletenessProof SoundProof DynBrooks MachineProof PackedRAM HashProof

def ArrivalKeyStep {σ : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length) (j : ℕ) : Prop :=
    let L := lvl (seededBuild P T seed) j
    ∀ (S : List ParseTree) (A : List Bool), (S=L.P ∧ A=L.AP) ∨ (S=L.T ∧ A=L.AT) →
      let Z := payload S A L.i L.w L.u L.c L.v
      let g := L.c+2
      ∀ r, (hr : r< Z.length) →
        let i := r%g
        let G := (slice Z (r/g*g) ((r/g+1)*g)).map (fun b=> b.2.label)
        let key := fun l => keyOf σ P.length L.i (G.take l)
        key (i+1)=key i++codeLabel σ P.length L.i (Z[r]'hr).2.label ∧
        (key i).length+levelBits σ P.length L.i≤ g*levelBits σ P.length L.i

def shortArrivalHashCode : Program := [.bor 4 46 46] ++ shortChildHashOps.map Assignment.instr

end ExactPatternStream.ImplementationProof
end

/- Stage.ShortPackedArrival -/
section
namespace ExactPatternStream.ImplementationProof
open CounterProof CompletenessProof SoundProof DynBrooks MachineProof PackedRAM HashProof

def ShortArrivalSpec {σ : ℕ} (w base off ret : ℕ) (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (j : ℕ) (pre post : Program) (tape : ℕ→BitVec w) (framed : Bool := false) : Prop :=
    let L := lvl (seededBuild P T seed) j
    let preHash := pre++shortArrivalHashCode
    let decoder := counterDispatchCode preHash.length
    let prePush := preHash++decoder
    let Q := prePush++stackChildCode prePush.length ret 10 11++post
    let g := L.c+2
    let depth := Nat.clog 2 g
    let n := T.length
    let k := kCnt σ P.length
    let width := slotBits k n
    let last := off+depth*width
    ∀ (S : List ParseTree) (A : List Bool), (S=L.P ∧ A=L.AP) ∨ (S=L.T ∧ A=L.AT) →
      let Z := payload S A L.i L.w L.u L.c L.v
      ∀ r, (hr : r< Z.length) →
      let i := r%g
      let G := (slice Z (r/g*g) ((r/g+1)*g)).map (fun b=> b.2.label)
      let key := fun idx => keyOf σ P.length L.i (G.take idx)
      let xs := payloadCounterInputs σ P.length L S A (r/g)
      let state := fun l => (xs.take l).foldl (slotsRead k n) (emptySlotStack k n depth)
      g*levelBits σ P.length L.i≤ w → ∀ c : Config w, c.pc=pre.length →
        (c.mem 41).toNat=(BitVec.ofBoolListBE (key i)).toNat → (c.mem 46).toNat=levelBits σ P.length L.i → c.mem 37=packedLabelWord w σ P.length L.i (Z[r]'hr).2.label →
        (c.mem 38).toNat=expBits σ P.length → (c.mem 39).toNat=σ → (c.mem 40).toNat=L.i →
        levelBits σ P.length L.i≤ w → 4*P.length<2^w →
        PadParameters w k base off width depth c → SlotsAt c.mem base off width ((state i).1++[(state i).2]) →
        width+1≤ w → n<2^w → 2*depth<2^w → last<2^w → base+last/w+1<2^w →
        ∃ t, let d := run Q tape c t
          d.pc=ret ∧ (d.mem 41).toNat=(BitVec.ofBoolListBE (key (i+1))).toNat ∧ SlotsAt d.mem base off width ((state (i+1)).1++[(state (i+1)).2]) ∧
          d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
          (if framed then ArrivalBitFrame c d base off last width ∧
            (∀ x∉insert 41 (insert 32 (stackSpan w base off last)), d.mem x=c.mem x)
           else (∀ x∉insert 41 (insert 32 (stackSpan w base off last)), d.mem x=c.mem x)) ∧
          ∀ s≤ t, (run Q tape c s).written⊆c.written∪insert 41 (insert 32 (stackSpan w base off last))

end ExactPatternStream.ImplementationProof
end

/- Stage.StackRootResult -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof HashProof PackedRAM

def stackRootReadOps (origin depth : ℕ) : List Assignment :=
  [⟨.mul,1,depth,27⟩,⟨.add,1,1,origin⟩,⟨.or,2,25,25⟩,⟨.or,3,26,26⟩,⟨.or,4,27,27⟩]

end ExactPatternStream.CounterProof
end

/- Stage.StackPaddingCount -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM

def stackPadCountOps : List Assignment :=
  [⟨.one,34,0,0⟩,⟨.shl,34,34,31⟩,⟨.sub,34,34,33⟩]

end ExactPatternStream.CounterProof
end

/- Stage.CounterRecordPadding -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM HashProof

def recordPaddingCode (entry : ℕ) : Program :=
  stackPadCountOps.map Assignment.instr ++ stackPaddingCode (entry+3) (entry+127)

structure RecordPaddingAt (Q : Program) (entry : ℕ) : Prop where
  count : ∀ j<3,Q[entry+j]?=stackPadCountOps[j]?.map Assignment.instr
  loop : PadLoopAt Q (entry+3) (entry+127)

end ExactPatternStream.CounterProof
end

/- Stage.ShortRecordArrival -/
section
namespace ExactPatternStream.ImplementationProof
open CounterProof CompletenessProof SoundProof DynBrooks MachineProof PackedRAM HashProof

def ShortRecordArrival {σ : ℕ} (w base start ret : ℕ) (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (j : ℕ) (pre post : Program) (tape : ℕ→BitVec w) : Prop :=
    let L := lvl (seededBuild P T seed) j
    let preHash := pre++shortArrivalHashCode
    let decoder := counterDispatchCode preHash.length
    let prePush := preHash++decoder
    let Q := prePush++stackChildCode prePush.length ret 10 11++post
    let g := L.c+2
    let depth := Nat.clog 2 g
    let n := T.length
    let k := kCnt σ P.length
    let width := slotBits k n
    ∀ (front tail : List Bool),
    let off := start+front.length
    let last := off+depth*width
    ∀ (S : List ParseTree) (A : List Bool), (S=L.P ∧ A=L.AP) ∨ (S=L.T ∧ A=L.AT) →
      let Z := payload S A L.i L.w L.u L.c L.v
      ∀ r, (hr : r< Z.length) →
      let i := r%g
      let G := (slice Z (r/g*g) ((r/g+1)*g)).map (fun b=> b.2.label)
      let key := fun idx => keyOf σ P.length L.i (G.take idx)
      let xs := payloadCounterInputs σ P.length L S A (r/g)
      let state := fun l => (xs.take l).foldl (slotsRead k n) (emptySlotStack k n depth)
      let record := fun l=> front++(counterFields width ((state l).1++[(state l).2])++tail)
      g*levelBits σ P.length L.i≤ w → ∀ c : Config w, c.pc=pre.length →
        (c.mem 41).toNat=(BitVec.ofBoolListBE (key i)).toNat → (c.mem 46).toNat=levelBits σ P.length L.i → c.mem 37=packedLabelWord w σ P.length L.i (Z[r]'hr).2.label →
        (c.mem 38).toNat=expBits σ P.length → (c.mem 39).toNat=σ → (c.mem 40).toNat=L.i →
        levelBits σ P.length L.i≤ w → 4*P.length<2^w →
        PadParameters w k base off width depth c → HeaderImage c base start (record i) →
        width+1≤ w → n<2^w → 2*depth<2^w → last<2^w → base+last/w+1<2^w →
        ∃ t, let d := run Q tape c t
          d.pc=ret ∧ (d.mem 41).toNat=(BitVec.ofBoolListBE (key (i+1))).toNat ∧ HeaderImage d base start (record (i+1)) ∧
          PadParameters w k base off width depth d ∧
          d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
          (∀ j,j< off ∨ last+width≤ j → readBit d.mem base j=readBit c.mem base j) ∧
          (∀ x∉insert 41 (insert 32 (stackSpan w base off last)), d.mem x=c.mem x) ∧
          ∀ s≤ t, (run Q tape c s).written⊆c.written∪insert 41 (insert 32 (stackSpan w base off last))

end ExactPatternStream.ImplementationProof
end

/- Stage.ShortRecordCallCode -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof HashProof CounterProof

def shortRecordCallCode (entry : ℕ) : Program :=
  [.bor 42 1 1]++shortArrivalHashCode++counterDispatchCode (entry+4)++
    stackChildCode (entry+19) (entry+143) 10 11++[.bor 1 42 42]

end ExactPatternStream.ImplementationProof
end

/- Stage.AlphaRecordCallCode -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof CounterProof

def alphaRecordNavOps : List Assignment :=
  [⟨.or,43,1,1⟩,⟨.or,2,25,25⟩,⟨.or,3,26,26⟩,⟨.or,10,31,31⟩]

def alphaRecordCallCode : Program := alphaRecordNavOps.map Assignment.instr++hashGuardedAlphaCode++[.bor 1 43 43]

structure AlphaRecordCallAt (Q : Program) (entry : ℕ) : Prop where
  navigate : ∀ j<4,Q[entry+j]?=alphaRecordNavOps[j]?.map Assignment.instr
  update : ∀ j<157,Q[entry+4+j]?=hashGuardedAlphaCode[j]?
  restore : Q[entry+161]?=some (.bor 1 43 43)

end ExactPatternStream.ImplementationProof
end

/- Stage.ShortRecordCall -/
section
namespace ExactPatternStream.ImplementationProof
open CounterProof CompletenessProof SoundProof DynBrooks MachineProof PackedRAM HashProof

def ShortRecordCall {σ : ℕ} (w base start : ℕ) (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (j : ℕ) (pre post : Program) (tape : ℕ→BitVec w) : Prop :=
    let L := lvl (seededBuild P T seed) j
    let Q := pre++shortRecordCallCode pre.length++post
    let g := L.c+2
    let depth := Nat.clog 2 g
    let n := T.length
    let k := kCnt σ P.length
    let width := slotBits k n
    ∀ (front tail : List Bool),
    let off := start+front.length
    let last := off+depth*width
    ∀ (S : List ParseTree) (A : List Bool), (S=L.P ∧ A=L.AP) ∨ (S=L.T ∧ A=L.AT) →
      let Z := payload S A L.i L.w L.u L.c L.v
      ∀ r, (hr : r< Z.length) →
      let i := r%g
      let G := (slice Z (r/g*g) ((r/g+1)*g)).map (fun b=> b.2.label)
      let key := fun idx => keyOf σ P.length L.i (G.take idx)
      let xs := payloadCounterInputs σ P.length L S A (r/g)
      let state := fun l => (xs.take l).foldl (slotsRead k n) (emptySlotStack k n depth)
      let record := fun l=> front++(counterFields width ((state l).1++[(state l).2])++tail)
      g*levelBits σ P.length L.i≤ w → ∀ c : Config w, c.pc=pre.length →
        (c.mem 41).toNat=(BitVec.ofBoolListBE (key i)).toNat → (c.mem 46).toNat=levelBits σ P.length L.i → c.mem 37=packedLabelWord w σ P.length L.i (Z[r]'hr).2.label →
        (c.mem 38).toNat=expBits σ P.length → (c.mem 39).toNat=σ → (c.mem 40).toNat=L.i →
        levelBits σ P.length L.i≤ w → 4*P.length<2^w →
        PadParameters w k base off width depth c → HeaderImage c base start (record i) →
        width+1≤ w → n<2^w → 2*depth<2^w → last<2^w → base+last/w+1<2^w →
        ∃ t, let d := run Q tape c t
          d.pc=pre.length+144 ∧ d.mem 1=c.mem 1 ∧ (d.mem 41).toNat=(BitVec.ofBoolListBE (key (i+1))).toNat ∧ HeaderImage d base start (record (i+1)) ∧
          PadParameters w k base off width depth d ∧
          d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
          (∀ j,j< off ∨ last+width≤ j → readBit d.mem base j=readBit c.mem base j) ∧
          (∀ x∈({33,34,35,36,37,38,39,40,44,45,46}:Finset ℕ),d.mem x=c.mem x) ∧
          ∀ s≤ t, (run Q tape c s).written⊆c.written∪(stackSpan w base off last∪Finset.range 48)

end ExactPatternStream.ImplementationProof
end

/- Stage.EmittedLastChild -/
section
namespace ExactPatternStream.ImplementationProof
open CounterProof SoundProof CompletenessProof

def streamChildLabel (zs : List (Bool×ParseTree)) (r : ℕ) (within : r< zs.length) : Label := zs[r].2.label

end ExactPatternStream.ImplementationProof
end

/- Stage.ShortRecordStep -/
section
namespace ExactPatternStream.ImplementationProof
open CounterProof DynBrooks MachineProof SoundProof PackedRAM CompletenessProof HashProof GroupReader

def ShortRecordStepSpec (framed : Bool) {σ w : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length) (j : ℕ)
    (pre post : Program) (tape : ℕ→BitVec w) (base start : ℕ) : Prop :=
  let p := pre++alphaRecordCallCode
  let Q := p++shortRecordCallCode p.length++post
  let L := lvl (seededBuild P T seed) j
  let n := T.length
  let m := P.length
  let k := kCnt σ m
  let bits := levelBits σ m L.i
  let h := countHashBits σ m L.i L.c
  let g := L.c+2
  let dt := Nat.clog 2 g
  let width := slotBits k n
  let u := packedLabelWord w σ m L.i L.u
  let v := packedLabelWord w σ m L.i L.v
  ∀ (S : List ParseTree) (A : List Bool), (S=L.P ∧ A=L.AP) ∨ (S=L.T ∧ A=L.AT) →
    let Z := payload S A L.i L.w L.u L.c L.v
    ∀ r, (valid : r< Z.length) →
      let i := r%g
      let x := streamChildLabel Z r valid
      let G := counterChildLabels L S A (r/g)
      let key := fun idx=> keyOf σ m L.i (G.take idx)
      let pred := fun idx=>(G.take idx).foldl (alphaRead L.i L.u L.v) none
      let vals := payloadCounterInputs σ m L S A (r/g)
      let state := fun idx=>(vals.take idx).foldl (slotsRead k n) (emptySlotStack k n dt)
      let slots := fun idx=>(state idx).1++[(state idx).2]
      ∀ (rs rh : Fin h→Bool) (tr : Fin g×Bool) (rr t : Fin g) (done spare : Bool),
        let front := counterRecordPrefix h bits L.c rs rh (fun z=> u.toNat.testBit z.val) (fun z=> v.toNat.testBit z.val) tr rr t
        let bank := start+front.length
        let last := bank+dt*width
        let foot := bank+(dt+1)*width
        let record := fun idx=> front++counterFields width (slots idx)++List.ofFn (counterAlphaFlags (pred idx) done spare)
        g*bits≤ hashB σ m → ∀ a : Config w, a.pc=pre.length → (a.mem 41).toNat=(BitVec.ofBoolListBE (key i)).toNat →
          PadParameters w k base bank width dt a → foot<2^w → base+foot/w+1<2^w →
          HeaderImage a base start (record i) → a.mem 1=BitVec.ofNat w start →
          a.mem 34=BitVec.ofNat w (340*hashB σ m) → a.mem 35=BitVec.ofNat w (if L.i=0 then bigL σ m else 0) →
          (a.mem 36).toNat=bits → a.mem 37=packedLabelWord w σ m L.i x →
          (a.mem 39).toNat=σ → (a.mem 40).toNat=L.i → (a.mem 38).toNat=expBits σ m →
          ∃ t,let d := run Q tape a t
            d.pc=pre.length+306 ∧ d.mem 1=a.mem 1 ∧ HeaderImage d base start (record (i+1)) ∧
            PadParameters w k base bank width dt d ∧ (d.mem 41).toNat=(BitVec.ofBoolListBE (key (i+1))).toNat ∧
            d.mem 44=MachineProof.bitWord w (counterAlphaFlags (pred (i+1)) done spare 2) ∧ (d.mem 46).toNat=bits ∧
            d.input=a.input ∧ d.output=a.output ∧ d.coinPos=a.coinPos ∧
            (∀ i∈({33,34,35,36,37,38,39,40}:Finset ℕ),d.mem i=a.mem i) ∧
            let charge := ∀ s≤ t,(run Q tape a s).written⊆a.written∪(stackSpan w base bank last∪(putFieldCells base foot w∪Finset.range 48))
            if framed then charge ∧ (∀ j,j< bank ∨ foot+5≤ j → readBit d.mem base j=readBit a.mem base j) else charge

end ExactPatternStream.ImplementationProof
end

/- Stage.LongPersistentChild -/
section
namespace ExactPatternStream.ImplementationProof
open CounterProof DynBrooks MachineProof SoundProof PackedRAM CompletenessProof HashProof GroupReader
set_option maxHeartbeats 1400000
set_option maxRecDepth 8000

def LongChildBody (save entry : ℕ) := longChildCounterCode save entry ++ alphaRecordCallCode

noncomputable abbrev longChildCells (w σ m i c base start save bank last foot : ℕ) :=
  (((Finset.Ico save (save+48)∪childProjectionCells w σ m i c base start)∪insert 32 (stackSpan w base bank last))∪
    (putFieldCells base foot w∪({17,18,43,44,45,46,47}:Finset ℕ)))

def PersistentLongResult {w σ m i c base start : ℕ} (Q : Program) (ω : ℕ→BitVec w) (a : Config w)
    (entry save width depth k bank last foot : ℕ) (ss : List (ℕ×ℕ)) (following : List Label)
    (seed : Fin (countHashBits σ m i c)→Bool) (u v : Fin (levelBits σ m i)→Bool) (tr : TriggerState c) (r t : Fin (c+2))
    (ds : List ℕ) (alpha : AlphaState) (done spare : Bool) : Prop :=
  ∃ clocks,let z:=run Q ω a clocks
    ∃ work : Fin (countHashBits σ m i c)→Bool,
      z.pc=entry+925 ∧ ParkedChild z σ m i c base start ss following ∧
      HeaderImage z base start (counterRecordPrefix _ _ c seed work u v tr r t++
        (counterFields width ds++List.ofFn (counterAlphaFlags alpha done spare))) ∧
      PadParameters w k base bank width depth z ∧
      z.mem 44=MachineProof.bitWord w (counterAlphaFlags alpha done spare 2) ∧
      (∀ l∈({1,33,34,35,36,37,38,39,40}:Finset ℕ),z.mem l=a.mem l) ∧
      (∀ l<48,z.mem (save+l)=a.mem l) ∧
      (∀ l,60≤ l → l< base → (l< save ∨ save+48≤ l) → z.mem l=a.mem l) ∧
      (∀ bit,bit< start ∨ foot+5≤ bit → readBit z.mem base bit=readBit a.mem base bit) ∧
      z.input=a.input ∧ z.output=a.output ∧ z.coinPos=a.coinPos ∧
      ∀ t≤ clocks,(run Q ω a t).written⊆a.written∪longChildCells w σ m i c base start save bank last foot

attribute [local irreducible] DynBrooks.run

def PersistentLongChild {σ w : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length) (j : ℕ)
    (pre post : Program) (ω : ℕ→BitVec w) (base start save : ℕ) : Prop :=
    let L:=lvl (seededBuild P T seed) j
    let m:=P.length
    let n:=T.length
    let k:=kCnt σ m
    let g:=L.c+2
    let dt:=Nat.clog 2 g
    let width:=slotBits k n
    let bits:=levelBits σ m L.i
    let h:=countHashBits σ m L.i L.c
    let u:=fun j : Fin bits=>(packedLabelWord w σ m L.i L.u).toNat.testBit j.val
    let v:=fun j : Fin bits=>(packedLabelWord w σ m L.i L.v).toNat.testBit j.val
    let Q:=pre++LongChildBody save pre.length++post
    ∀ (S : List ParseTree) (A : List Bool), (S=L.P ∧ A=L.AP) ∨ (S=L.T ∧ A=L.AT) →
    let Z:=payload S A L.i L.w L.u L.c L.v
    ∀ (r : ℕ),(valid : r< Z.length) →
    let idx:=r%g
    let x:=streamChildLabel Z r valid
    let G:=counterChildLabels L S A (r/g)
    let pred:=fun l=>(G.take l).foldl (alphaRead L.i L.u L.v) none
    let vals:=payloadCounterInputs σ m L S A (r/g)
    let state:=fun l=>(vals.take l).foldl (slotsRead k n) (emptySlotStack k n dt)
    let slots:=fun l=>(state l).1++[(state l).2]
    let idxNext:=Nat.succ idx
    let history:=G.take idxNext
    let slotsNext:=slots idxNext
    let predNext:=pred idxNext
    ∀ (rs rh : Fin h→Bool) (tr : TriggerState L.c) (rr t : Fin g) (done spare : Bool) (ss : List (ℕ×ℕ)),
    let front:=counterRecordPrefix h bits L.c rs rh u v tr rr t
    let bank:=start+front.length
    let last:=bank+dt*width
    let foot:=bank+(dt+1)*width
    ss.length=childProjectionDepth σ m L.i L.c →
    childProjectionEnd σ m L.i L.c start≤ start+2*h →
    ChildProjectionFits w σ m L.i L.c base start →
    ∀ a : Config w,a.pc=pre.length → LongChildArgs a σ m L.i L.c base start x →
    ParkedChild a σ m L.i L.c base start ss (G.take idx) →
    PadParameters w k base bank width dt a → foot<2^w → base+foot/w+1<2^w →
    HeaderImage a base start (front++(counterFields width (slots idx)++List.ofFn (counterAlphaFlags (pred idx) done spare))) →
    (a.mem 38).toNat=expBits σ m → (a.mem 39).toNat=σ → (a.mem 40).toNat=L.i →
    PersistentLongResult (σ:=σ) (m:=m) (i:=L.i) (c:=L.c) (base:=base) (start:=start) Q ω a pre.length save width dt k bank last foot ss history rs u v tr rr t
      slotsNext predNext done spare

end ExactPatternStream.ImplementationProof
end

/- Stage.ShortKeyBankArgs -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof HashProof CounterProof PackedRAM

def shortBankArgs : List Assignment :=
  [⟨.or,42,1,1⟩,⟨.one,8,0,0⟩,⟨.add,9,31,31⟩,⟨.add,9,9,31⟩,
   ⟨.add,9,9,35⟩,⟨.mul,9,34,9⟩,⟨.shr,9,9,8⟩,⟨.add,1,42,9⟩,
   ⟨.or,2,25,25⟩,⟨.or,3,26,26⟩,⟨.mul,4,33,36⟩,⟨.or,15,41,41⟩]

structure ShortBankArgs {w : ℕ} (a : Config w) (σ m i c base start bits : ℕ) : Prop where
  pointer : a.mem 1=BitVec.ofNat w start
  word : (a.mem 25).toNat=w
  heap : (a.mem 26).toNat=base
  depth : (a.mem 31).toNat=Nat.clog 2 (c+2)
  arity : (a.mem 33).toNat=c+2
  scale : a.mem 34=BitVec.ofNat w (340*hashB σ m)
  root : a.mem 35=BitVec.ofNat w (if i=0 then bigL σ m else 0)
  labelSize : (a.mem 36).toNat=bits

end ExactPatternStream.ImplementationProof
end

/- Stage.ShortKeyBank -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof HashProof CounterProof PackedRAM

def saveShortBank : Program := shortBankArgs.map Assignment.instr ++ putFieldCode ++ [.bor 1 42 42]

def readShortBank : Program := shortBankArgs.map Assignment.instr ++ getFieldCode ++ [.bor 1 42 42,.bor 41 7 7]

end ExactPatternStream.ImplementationProof
end

/- Stage.ShortKeyBankImage -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof HashProof CounterProof PackedRAM

def shortBankImage {h : ℕ} (old : Fin h → Bool) (width digit : ℕ) (j : Fin h) : Bool :=
  if j.val< width then digit.testBit j.val else old j

end ExactPatternStream.ImplementationProof
end

/- Stage.ShortPersistentChild -/
section
namespace ExactPatternStream.ImplementationProof
open CounterProof DynBrooks MachineProof SoundProof PackedRAM CompletenessProof HashProof GroupReader

def PersistentShortChild {σ w : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length) (j : ℕ)
    (pre post : Program) (tape : ℕ→BitVec w) (base start : ℕ) : Prop :=
  let preStep := pre++readShortBank
  let p := preStep++alphaRecordCallCode
  let preSave := p++shortRecordCallCode p.length
  let Q := preSave++saveShortBank++post
  let L := lvl (seededBuild P T seed) j
  let n := T.length
  let m := P.length
  let k := kCnt σ m
  let bits := levelBits σ m L.i
  let h := countHashBits σ m L.i L.c
  let g := L.c+2
  let dt := Nat.clog 2 g
  let width := slotBits k n
  let u := packedLabelWord w σ m L.i L.u
  let v := packedLabelWord w σ m L.i L.v
  ∀ (S : List ParseTree) (A : List Bool), (S=L.P ∧ A=L.AP) ∨ (S=L.T ∧ A=L.AT) →
    let Z := payload S A L.i L.w L.u L.c L.v
    ∀ r, (valid : r< Z.length) →
      let i := r%g
      let x := streamChildLabel Z r valid
      let G := counterChildLabels L S A (r/g)
      let key := fun idx=> keyOf σ m L.i (G.take idx)
      let pred := fun idx=>(G.take idx).foldl (alphaRead L.i L.u L.v) none
      let vals := payloadCounterInputs σ m L S A (r/g)
      let state := fun idx=>(vals.take idx).foldl (slotsRead k n) (emptySlotStack k n dt)
      let slots := fun idx=>(state idx).1++[(state idx).2]
      ∀ (rs rh : Fin h→Bool) (tr : Fin g×Bool) (rr t : Fin g) (done spare : Bool),
        let saved := fun idx=> shortBankImage rh (g*bits) (BitVec.ofBoolListBE (key idx)).toNat
        let front := fun idx=> counterRecordPrefix h bits L.c rs (saved idx) (fun z=> u.toNat.testBit z.val) (fun z=> v.toNat.testBit z.val) tr rr t
        let bank := start+(front i).length
        let last := bank+dt*width
        let foot := bank+(dt+1)*width
        let record := fun idx=> front idx++counterFields width (slots idx)++List.ofFn (counterAlphaFlags (pred idx) done spare)
        g*bits≤ hashB σ m → ∀ a : Config w, a.pc=pre.length → (a.mem 33).toNat=g →
          PadParameters w k base bank width dt a → foot<2^w → base+foot/w+1<2^w →
          HeaderImage a base start (record i) → a.mem 1=BitVec.ofNat w start →
          a.mem 34=BitVec.ofNat w (340*hashB σ m) → a.mem 35=BitVec.ofNat w (if L.i=0 then bigL σ m else 0) →
          (a.mem 36).toNat=bits → a.mem 37=packedLabelWord w σ m L.i x →
          (a.mem 39).toNat=σ → (a.mem 40).toNat=L.i → (a.mem 38).toNat=expBits σ m →
          ∃ t,let d := run Q tape a t
            d.pc=pre.length+375 ∧ d.mem 1=a.mem 1 ∧ HeaderImage d base start (record (i+1)) ∧
            PadParameters w k base bank width dt d ∧
            d.mem 44=MachineProof.bitWord w (counterAlphaFlags (pred (i+1)) done spare 2) ∧ (d.mem 46).toNat=bits ∧
            d.input=a.input ∧ d.output=a.output ∧ d.coinPos=a.coinPos ∧
            (∀ i∈({33,34,35,36,37,38,39,40}:Finset ℕ),d.mem i=a.mem i) ∧
            (∀ j,j< start ∨ foot+5≤ j → readBit d.mem base j=readBit a.mem base j) ∧
            ∀ s≤ t,(run Q tape a s).written⊆a.written∪(stackSpan w base bank last∪(putFieldCells base foot w∪(putFieldCells base (start+h) w∪Finset.range 48)))

end ExactPatternStream.ImplementationProof
end

/- Stage.TextPassMeaning -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof SoundProof CompletenessProof OnlineReport GroupReader

def ParkedWorkBits (w σ m i c base start : ℕ) (words : List (ℕ×ℕ)) (children : List Label)
    (work : Fin (countHashBits σ m i c)→Bool) : Prop :=
  ∃ d : Config w, ParkedChild d σ m i c base start words children ∧
    HeaderImage d base (start+countHashBits σ m i c) (List.ofFn work)

def groupCounterState (σ m n c : ℕ) (xs : List Label) :=
  let k:=kCnt σ m
  let depth:=Nat.clog 2 (c+2)
  (xs.map (cntOf σ m)).foldl (slotsRead k n) (emptySlotStack k n depth)

def GroupPayloadMeaning {σ m : ℕ} (seed : Seeds σ m) (w n base start : ℕ)
    (L : Level) (q : TriggerState L.c) (rem : Fin (L.c+2)) (children : List Label) (bytes : List Bool) : Prop :=
  let cap:=countHashBits σ m L.i L.c
  let width:=levelBits σ m L.i
  let keyLength:=(L.c+2)*width
  let rowSeed:=levelSeed seed L.i keyLength
  let rowWords:=(List.ofFn rowSeed).map (fun y=>(y.1.val,y.2.val))
  let first:=fun j : Fin width=>(packedLabelWord w σ m L.i L.u).toNat.testBit j.val
  let second:=fun j : Fin width=>(packedLabelWord w σ m L.i L.v).toNat.testBit j.val
  let stack:=groupCounterState σ m n L.c children
  let flags:=children.foldl (alphaRead L.i L.u L.v) none
  ∃ (work : Fin cap→Bool) (root : ℕ) (done spare : Bool),
    (keyLength≤ hashB σ m → root≠0 → ∃ old,work=shortBankImage old keyLength (BitVec.ofBoolListBE (keyOf σ m L.i children)).toNat) ∧
    (hashB σ m< keyLength → root≠0 → ParkedWorkBits w σ m L.i L.c base start rowWords children work) ∧
    (root=stack.2 ∨ (children=[] ∧ root=0)) ∧
    bytes=counterRecordPrefix cap width L.c (counterRecordSeed rowSeed) work first second q 0 rem++
      (counterFields (slotBits (kCnt σ m) n) (stack.1++[root])++List.ofFn (counterAlphaFlags flags done spare))

noncomputable def textRowAtHistory {σ : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length) (w i : ℕ)
    (hist : List Label) (bytes : List Bool) : Prop :=
  let B:=seededBuild P T seed
  let L:=lvl B i
  let g:=L.c+2
  let pos:=padRho (labels L.T) L.AT L.u L.c L.v hist.length
  let q:=hist.foldl (padNext L.u L.v L.c) (triggerStart L.c (decide (i=0)),padResidue L.c (-1))
  let seen:=(counterChildLabels L L.T L.AT (pos/g)).take (pos%g)
  GroupPayloadMeaning seed w T.length (promotionHeapBase w σ P.length)
    (trainedPayloadStart σ P.length T.length B i) L q.1 q.2 seen bytes

noncomputable def countedTextMeaning {σ : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (w j : ℕ) : TextRowMeaning LaneMemory :=
  fun i _ bytes => textRowAtHistory P T seed w i (textChildHistory P T seed i j) bytes

end ExactPatternStream.ImplementationProof
end

/- Stage.ShortGroupReset -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof HashProof CounterProof PackedRAM

def shortResetArgs : List Assignment :=
  [⟨.or,42,1,1⟩,⟨.mul,1,31,27⟩,⟨.add,1,1,30⟩,⟨.or,2,25,25⟩,⟨.or,3,26,26⟩,
   ⟨.one,15,0,0⟩,⟨.add,4,27,15⟩,⟨.add,4,4,15⟩,⟨.add,4,4,15⟩]

def shortResetTail : Program := shortResetArgs.map Assignment.instr ++ putFieldCode ++ [.bor 1 42 42]

end ExactPatternStream.ImplementationProof
end

/- Stage.ShortGroupStart -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof HashProof CounterProof PackedRAM

def shortGroupStart : Program := [.sub 41 41 41]++saveShortBank++shortResetTail

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassMeaning -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof CompletenessProof OnlineReport GroupReader

noncomputable def patternRowsAt {σ p : ℕ} (P T : List (Fin σ)) (s : Seeds σ P.length) (a : ZMod p) (j : ℕ) :
    PatternBank LaneMemory :=
  match publicPatternState P T s a j with
  | .reading fs _ _ => fs
  | .finished _ => []

noncomputable def patternPayloadAt {σ : ℕ} (P T : List (Fin σ)) (s : Seeds σ P.length) (w i k : ℕ)
    (bytes : List Bool) : Prop :=
  let B:=seededBuild P T s
  let L:=lvl B i
  let pos:=padRho (labels L.P) L.AP L.u L.c L.v k
  let hist:=(labels L.P).take k
  let cur:=hist.foldl (padNext L.u L.v L.c) (triggerStart L.c false,padResidue L.c (-1))
  GroupPayloadMeaning s w T.length (promotionHeapBase w σ P.length) (trainedPayloadStart σ P.length T.length B i)
    L cur.1 cur.2 ((counterChildLabels L L.P L.AP (pos/L.g)).take (pos%L.g)) bytes

noncomputable def countedPatternMeaning {σ p : ℕ} (P T : List (Fin σ)) (s : Seeds σ P.length)
    (a : ZMod p) (w j : ℕ) : TextRowMeaning LaneMemory :=
  fun i _ bits=> patternPayloadAt P T s w i
    (patternChildOrdinal P (lvl (seededBuild P T s) i) (patternRowsAt P T s a j) i j) bits

end ExactPatternStream.ImplementationProof
end

/- Stage.TextResetMeaning -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof CounterProof HashProof PackedRAM SoundProof OnlineReport GroupReader
set_option maxRecDepth 5000
set_option maxHeartbeats 800000

def TextFrozenRow {σ : ℕ} (P T : List (Fin σ)) (s : Seeds σ P.length) (w i : ℕ) (bytes : List Bool) : Prop :=
  let L:=lvl (seededBuild P T s) i
  let width:=levelBits σ P.length i
  let cap:=countHashBits σ P.length i L.c
  let key:=counterRecordSeed (cap:=cap) (levelSeed s i ((L.c+2)*width))
  let u:=fun j : Fin width=>(packedLabelWord w σ P.length i L.u).toNat.testBit j.val
  let v:=fun j : Fin width=>(packedLabelWord w σ P.length i L.v).toNat.testBit j.val
  ∃ (work : Fin cap→Bool) (rest : List Bool),bytes=List.ofFn key++(List.ofFn work++((List.ofFn u++List.ofFn v)++rest))

end ExactPatternStream.ImplementationProof
end

/- Stage.CountedKernelImplementation -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof SeedRow OnlineReport MeasureTheory MainProof
set_option maxRecDepth 7000
set_option maxHeartbeats 1500000

structure CountedKernelAt {σ w : ℕ} (P T : List (Fin σ)) (s : Seeds σ P.length)
    (a : ZMod (residualPrime T.length P.length σ).val) (patternRow textRow : ℕ→Program) (ω : Tape w) : Prop where
  pattern : let sweep:=patternSweepProgram 3312 patternRow
    let Q:=countedPatternProgram sweep textRow
    let meaning:=countedPatternMeaning P T s a w
    ∀ j (hj : j< P.length) (fs : PatternBank LaneMemory) (rows : List LearnedRow) (top : TopRegisters (residualPrime T.length P.length σ).val),
    publicPatternState P T s a j=.reading fs rows top →
    ∀ ls stage rest x tot,TextVisit ((2^w-1)/2) fs (.raw P[j].val) ls (stage::rest) (some x) tot →
      let B:=seededBuild P T s
      let pc:=patternScanEntry 3312+82
      let bank:=fun cut=> PatternPackedRows (w:=w) P T s top.index (mixedTextMeaning (meaning j) (meaning (j+1)) cut)
      TextRowEvaluatorBetween Q ω σ P.length T.length (promotionHeapBase w σ P.length) top.index ((2^w-1)/2)
        pc (pc+(patternRow pc).length) (trainedCounts B) (fun i=>(lvl B i).w) (bank ls.length) (bank (ls.length+1))
        (trainedParentArena w σ P.length T.length B top.index) ls stage rest x tot
  text : let sweep:=patternSweepProgram 3312 patternRow
    let Q:=countedPatternProgram sweep textRow
    let B:=seededBuild P T s
    let h:=topIndex B
    let base:=promotionHeapBase w σ P.length
    let counts:=trainedCounts B
    let widths:=fun j=>(lvl B j).w
    let pos:=learnedReadAddress sweep+textLeafInputCode.length+25+82
    let pat:=learnPattern s a T.length (rawEvents P)
    let arena:=trainedParentArena w σ P.length T.length B h
    let meaning:=countedTextMeaning P T s w
    ∀ i (hi : i< T.length) ls f rest y tot,
      let mix:=mixedTextMeaning (meaning i) (meaning (i+1))
      TextVisit pat.residual.1 (publicTextPacketState P T s a i).1 (.raw T[i].val) ls (f::rest) (some y) tot →
      TextRowEvaluatorBetween Q ω σ P.length T.length base h pat.residual.1 pos (pos+(textRow pos).length) counts widths
        (TextPackedRows σ P.length T.length base h counts widths (mix ls.length))
        (TextPackedRows σ P.length T.length base h counts widths (mix (ls.length+1))) arena ls f rest y tot

def CountedKernelRealization : Prop := ∀ k : ℕ,∃ (patternRow textRow : ℕ→Program) (W : ℕ),∀ cw,W≤ cw →
    ∀ {σ : ℕ} (P T : List (Fin σ)) (hm : 1≤ P.length),P.length≤ T.length → T.length≤2*P.length →
      3≤ T.length → σ≤ T.length^k → P≠List.replicate P.length (P[0]'hm) →
      ∀ (s : Seeds σ P.length) (a : ZMod (residualPrime T.length P.length σ).val) (ω : Tape (cw*ell T.length)),
      CountedKernelAt P T s a patternRow textRow ω

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassVirgin -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof HashProof CounterProof PackedRAM GroupReader

def patternRootArgs : List Assignment :=
  [⟨.mul,1,31,27⟩,⟨.add,1,1,30⟩,⟨.or,2,25,25⟩,⟨.or,3,26,26⟩,⟨.or,4,27,27⟩]

def patternRootGuard (fresh ready : ℕ) : Program :=
  (copyBank 1 408 10).map Assignment.instr++patternRootArgs.map Assignment.instr++
    getFieldCode++[.bor 233 7 7]++(copyBank 408 1 10).map Assignment.instr++
    [.sub 233 233 8,.bltz 233 fresh,.jmp ready]

structure PatternRootAt (Q : Program) (e fresh ready : ℕ) : Prop where
  save : ∀ j<10,Q[e+j]?=(copyBank 1 408 10)[j]?.map Assignment.instr
  args : ∀ j<5,Q[e+10+j]?=patternRootArgs[j]?.map Assignment.instr
  get : ∀ j<16,Q[e+15+j]?=getFieldCode[j]?
  move : Q[e+31]?=some (.bor 233 7 7)
  restore : ∀ j<10,Q[e+32+j]?=(copyBank 408 1 10)[j]?.map Assignment.instr
  test : Q[e+42]?=some (.sub 233 233 8)
  yes : Q[e+43]?=some (.bltz 233 fresh)
  no : Q[e+44]?=some (.jmp ready)

set_option maxRecDepth 5500
set_option maxHeartbeats 850000

end ExactPatternStream.ImplementationProof
end

/- Stage.LongChildScannedRestart -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof ImplementationProof
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

def scannedFreshGroupCode (entry : ℕ) : Program :=
  scannedGroupCode ++ (hashRoundCountCode.take 21).map (offsetInstr (entry+34)) ++
    scannedBankOps.map Assignment.instr ++ projectionGroupStartCode (entry+65)

structure ScannedFreshGroupAt (P : Program) (entry : ℕ) : Prop where
  prep : ∀ j < 34,P[entry+j]?=scannedGroupCode[j]?
  rounds : AtBoundary P hashRoundCountCode (entry+34) 21
  banks : ∀ j < 10,P[entry+55+j]?=scannedBankOps[j]?.map Assignment.instr
  runGroup : ProjectionGroupStartAt P (entry+65)

end ExactPatternStream.HashProof
end

/- Stage.LongChildProtectedRestart -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM ImplementationProof CounterProof SoundProof
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

def protectedRestartCode (bank entry : ℕ) :=
  childBankCopy 0 bank ++ scannedFreshGroupCode (entry+48) ++ childBankCopy bank 0

end ExactPatternStream.HashProof
end

/- Stage.PatternPassNormalizeFrame -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof HashProof CounterProof PackedRAM GroupReader

def patternProtect (core : Program) : Program :=
  (copyBank 0 408 48).map Assignment.instr++core++(copyBank 408 0 48).map Assignment.instr

structure PatternProtectAt (Q : Program) (e : ℕ) (core : Program) : Prop where
  save : ∀ j<48,Q[e+j]?=(copyBank 0 408 48)[j]?.map Assignment.instr
  call : ∀ j< core.length,Q[e+48+j]?=core[j]?
  restore : ∀ j<48,Q[e+48+core.length+j]?=(copyBank 408 0 48)[j]?.map Assignment.instr

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassMode -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof HashProof CounterProof PackedRAM GroupReader SeedRow

def patternModeOps : List Assignment :=
  [⟨.add,408,8,8⟩,⟨.sub,409,28,408⟩,⟨.mul,408,408,408⟩,
   ⟨.shl,409,409,408⟩,⟨.mul,408,33,36⟩,⟨.sub,233,409,408⟩]

def patternModeCode (short long : ℕ) : Program :=
  patternModeOps.map Assignment.instr++[.bltz 233 long,.jmp short]

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassNormalizeLong -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof HashProof CounterProof PackedRAM GroupReader

set_option maxRecDepth 8000
set_option maxHeartbeats 1400000

def normalizeLongCode (e : ℕ) := patternProtect shortResetTail++protectedRestartCode 408 (e+132)

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassNormalizedProgram -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof HashProof PackedRAM

set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

def normalizedShortEntry (e : ℕ) := e+225
def normalizedLongGate (e : ℕ) (shortBody : ℕ→Program) :=
  normalizedShortEntry e+(shortBody (normalizedShortEntry e)).length+1
def normalizedLongEntry (e : ℕ) (shortBody : ℕ→Program) := normalizedLongGate e shortBody+487
def normalizedRowExit (e : ℕ) (shortBody longBody : ℕ→Program) :=
  normalizedLongEntry e shortBody+(longBody (normalizedLongEntry e shortBody)).length

def patternNormalizedRow (shortBody longBody : ℕ→Program) (e : ℕ) : Program :=
  let gate:=normalizedLongGate e shortBody
  let s:=normalizedShortEntry e
  let l:=normalizedLongEntry e shortBody
  patternModeCode (e+8) gate++patternRootGuard (e+53) s++patternProtect shortGroupStart++
    shortBody s++[.jmp (normalizedRowExit e shortBody longBody)]++
    patternRootGuard (gate+45) l++normalizeLongCode (gate+45)++longBody l

def NormalizedCodeAt (Q : Program) (e : ℕ) (code : Program) := ∀ i< code.length,Q[e+i]?=code[i]?

structure PatternNormalizedAt (Q : Program) (e : ℕ) (shortBody longBody : ℕ→Program) : Prop where
  mode : NormalizedCodeAt Q e (patternModeCode (e+8) (normalizedLongGate e shortBody))
  shortGate : PatternRootAt Q (e+8) (e+53) (normalizedShortEntry e)
  shortInit : PatternProtectAt Q (e+53) shortGroupStart
  shortCall : NormalizedCodeAt Q (normalizedShortEntry e) (shortBody (normalizedShortEntry e))
  shortReturn : Q[normalizedShortEntry e+(shortBody (normalizedShortEntry e)).length]?=some (.jmp (normalizedRowExit e shortBody longBody))
  longGate : PatternRootAt Q (normalizedLongGate e shortBody) (normalizedLongGate e shortBody+45) (normalizedLongEntry e shortBody)
  longInit : NormalizedCodeAt Q (normalizedLongGate e shortBody+45) (normalizeLongCode (normalizedLongGate e shortBody+45))
  longCall : NormalizedCodeAt Q (normalizedLongEntry e shortBody) (longBody (normalizedLongEntry e shortBody))

end ExactPatternStream.ImplementationProof
end

/- Stage.SweepPassLoad -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof PackedRAM HashProof CounterProof

def sweepSecondField : List Assignment :=
  [⟨.or,25,2,2⟩,⟨.or,26,3,3⟩,⟨.or,27,1,1⟩,⟨.or,28,7,7⟩,
   ⟨.add,1,1,4⟩,⟨.add,1,1,24⟩,⟨.or,4,24,24⟩]

def sweepPrepareTrigger : List Assignment :=
  [⟨.or,20,7,7⟩,⟨.one,8,0,0⟩,⟨.shr,4,28,8⟩,⟨.add,9,8,8⟩,⟨.mod,5,28,9⟩,
   ⟨.or,0,29,29⟩,⟨.or,1,30,30⟩,⟨.or,2,31,31⟩,⟨.or,3,32,32⟩,⟨.or,6,33,33⟩,⟨.or,7,34,34⟩]

def sweepLoadCode : Program := getFieldCode ++ sweepSecondField.map Assignment.instr ++
  getFieldCode ++ sweepPrepareTrigger.map Assignment.instr

set_option maxRecDepth 4000

end ExactPatternStream.MachineProof
end

/- Stage.SweepPassLane -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof PackedRAM HashProof SoundProof

def sweepLaneCode : Program :=
  sweepLoadCode ++ sweepControlOps.map Assignment.instr ++ sweepStoreCode

end ExactPatternStream.MachineProof
end

/- Stage.SweepPassChildArgs -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof PackedRAM HashProof SoundProof

def sweepSwitchLabel : List Assignment :=
  [⟨.or,29,37,37⟩,⟨.or,34,0,0⟩,⟨.or,37,44,44⟩]

def sweepChildOperands : List Assignment :=
  [⟨.or,24,31,31⟩,⟨.one,8,0,0⟩,⟨.add,9,8,8⟩,⟨.sub,32,33,9⟩,⟨.or,33,0,0⟩,
   ⟨.add,4,24,8⟩,⟨.add,9,24,24⟩,⟨.add,9,9,4⟩,⟨.sub,1,30,9⟩,
   ⟨.or,30,44,44⟩,⟨.or,31,45,45⟩,⟨.or,2,25,25⟩,⟨.or,3,26,26⟩]

def sweepChildArgs := packedAlphaInputOps ++ sweepSwitchLabel ++ packedAlphaInputOps ++ sweepChildOperands

set_option maxRecDepth 4000
set_option maxHeartbeats 1000000

end ExactPatternStream.MachineProof
end

/- Stage.SweepPassAfterChild -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof PackedRAM HashProof SoundProof CounterProof

def sweepOpenChild : List Assignment := [⟨.or,2,25,25⟩,⟨.or,3,26,26⟩,⟨.or,10,31,31⟩]

def sweepAfterChildCode : Program := sweepOpenChild.map Assignment.instr ++
  (trainedRecordCode ++ (sweepChildArgs.map Assignment.instr ++ sweepLaneCode))

set_option maxRecDepth 6000
set_option maxHeartbeats 1400000

end ExactPatternStream.MachineProof
end

/- Stage.SweepPassRoute -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof SoundProof PackedRAM CounterProof

def sweepParkResult : List Assignment :=
  [⟨.or,150,21,21⟩,⟨.or,152,21,21⟩,⟨.one,154,0,0⟩,⟨.sub,155,22,154⟩,⟨.sub,156,21,154⟩]

def sweepRouteTail (partialPC closePC paddedPC : ℕ) : Program :=
  sweepParkResult.map Assignment.instr ++ (copyBank 408 0 48).map Assignment.instr ++
    [.bltz 155 partialPC,.bltz 156 closePC,.jmp paddedPC]

def sweepRouteTarget (partialPC closePC paddedPC count : ℕ) (complete : Bool) :=
  if complete then if count=0 then closePC else paddedPC else partialPC

end ExactPatternStream.MachineProof
end

/- Stage.SweepPassDispatch -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof SoundProof PackedRAM HashProof CounterProof

def sweepDispatchCode (partialPC closePC paddedPC : ℕ) : Program :=
  (copyBank 0 408 48).map Assignment.instr ++ sweepAfterChildCode ++ sweepRouteTail partialPC closePC paddedPC

set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

end ExactPatternStream.MachineProof
end

/- Stage.HashReturnPrepare -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof

def hashReturnPrepareOps (flagReg : ℕ) : List Assignment :=
  [⟨.or,44,flagReg,flagReg⟩,⟨.mul,46,33,46⟩,⟨.one,14,0,0⟩,⟨.add,15,14,14⟩,
   ⟨.sub,45,28,15⟩,⟨.add,15,15,15⟩,⟨.shl,45,45,15⟩]

end ExactPatternStream.HashProof
end

/- Stage.GroupLabelFinish -/
section
namespace ExactPatternStream.ImplementationProof
open CounterProof DynBrooks MachineProof SoundProof PackedRAM HashProof

def hashFinishOps (L b : ℕ) : List Assignment :=
  if L≤ b then shortHashEndOps else pairHashEndOps

def HashEndRegisters {w L b : ℕ} (s : HSeed L b) (xs : List Bool) (c : Config w) : Prop :=
  if L≤ b then (c.mem 41).toNat=(BitVec.ofBoolListBE xs).toNat ∧ (c.mem 5).toNat=b-L
  else
    let seeds := (List.ofFn s).map (fun z=>(z.1.val,z.2.val))
    let pair := slotReaderFinalPair L b (hashPrime b) seeds xs
    (c.mem 7).toNat=pair.1 ∧ (c.mem 8).toNat=pair.2 ∧
    (c.mem 4).toNat=hashQ b ∧ (c.mem 5).toNat=b-2*hashQ b

def GroupReturn {σ m w L : ℕ} (Q : Program) (ω : ℕ→BitVec w) (i N base off : ℕ)
    (key : List Bool) (values : List (ℕ×ℕ)) (flag : Bool) (t : ℕ)
    (seed : HSeed L (hashB σ m)) (answer : Label) : Prop :=
    let b := hashB σ m
    let k := kCnt σ m
    let clocks := (hashFinishOps L b).length
    let padded := values++List.replicate (2^t-values.length) (0,0)
    let q := padded.foldl (slotsRead k N) (emptySlotStack k N t)
    let width := slotBits k N
    let pos := off+t*width
    ∀ c : Config w, HashEndRegisters seed key c →
      (∀ j< clocks,Q[c.pc+j]?=(hashFinishOps L b)[j]?.map Assignment.instr) →
      (∀ j<5,Q[c.pc+clocks+j]?=(stackRootReadOps 30 31)[j]?.map Assignment.instr) →
      (∀ j<16,Q[c.pc+clocks+5+j]?=getFieldCode[j]?) →
      (∀ j<10,Q[c.pc+clocks+21+j]?=parentPublishOps[j]?.map Assignment.instr) →
      42≤ base → SlotsAt c.mem base off width (q.1++[q.2]) → width≤ w →
      (c.mem 30).toNat=off → (c.mem 31).toNat=t → (c.mem 25).toNat=w →
      (c.mem 26).toNat=base → (c.mem 27).toNat=width → pos<2^w → base+pos/w+1<2^w →
      (c.mem 23).toNat=2^(k+1) → (c.mem 38).toNat=expBits σ m → (c.mem 44).toNat=flag.toNat →
      let d := run Q ω c (clocks+31)
      d.pc=c.pc+clocks+31 ∧ d.mem 37=packedLabelWord w σ m (i+1) answer ∧
      d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
      (∀ j∉({37,41}:Finset ℕ)∪Finset.range 17,d.mem j=c.mem j) ∧
      ∀ u≤ clocks+31,(run Q ω c u).written ⊆ c.written∪(({37,41}:Finset ℕ)∪Finset.range 17)

end ExactPatternStream.ImplementationProof
end

/- Stage.UniformGroupReturnCode -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof HashProof CounterProof

def publishedReturnBlock (ops : List Assignment) (ret : ℕ) : Program :=
  ops.map Assignment.instr ++ (stackRootReadOps 30 31).map Assignment.instr ++
    getFieldCode ++ parentPublishOps.map Assignment.instr ++ [.jmp ret]

def uniformGroupReturnCode (entry ret : ℕ) : Program :=
  hashReturnSelectCode entry (entry+50) (entry+11) ++
    publishedReturnBlock pairHashEndOps ret ++ publishedReturnBlock shortHashEndOps ret

structure ReturnBlockAt (Q : Program) (entry ret : ℕ) (ops : List Assignment) : Prop where
  hash : ∀ j< ops.length,Q[entry+j]?=ops[j]?.map Assignment.instr
  addr : ∀ j<5,Q[entry+ops.length+j]?=(stackRootReadOps 30 31)[j]?.map Assignment.instr
  load : ∀ j<16,Q[entry+ops.length+5+j]?=getFieldCode[j]?
  publish : ∀ j<10,Q[entry+ops.length+21+j]?=parentPublishOps[j]?.map Assignment.instr
  leave : Q[entry+ops.length+31]?=some (.jmp ret)

structure UniformReturnAt (Q : Program) (entry ret : ℕ) : Prop where
  select : ∀ j<11,Q[entry+j]?=(hashReturnSelectCode entry (entry+50) (entry+11))[j]?
  pair : ReturnBlockAt Q (entry+11) ret pairHashEndOps
  raw : ReturnBlockAt Q (entry+50) ret shortHashEndOps

end ExactPatternStream.ImplementationProof
end

/- Stage.UniformGroupReturn -/
section
namespace ExactPatternStream.ImplementationProof
open CounterProof DynBrooks MachineProof SoundProof PackedRAM HashProof

def HashTerminalData {w L b : ℕ} (s : HSeed L b) (key : List Bool) (c : Config w) : Prop :=
  if L≤ b then (c.mem 41).toNat=(BitVec.ofBoolListBE key).toNat else
    let seeds := (List.ofFn s).map (fun z=>(z.1.val,z.2.val))
    let pair := slotReaderFinalPair L b (hashPrime b) seeds key
    (c.mem 7).toNat=pair.1 ∧ (c.mem 8).toNat=pair.2

def UniformGroupReturn {σ m w L : ℕ} (Q : Program) (tape : ℕ→BitVec w) (entry ret i N base off : ℕ)
    (key : List Bool) (values : List (ℕ×ℕ)) (flag : Bool) (t : ℕ)
    (seed : HSeed L (hashB σ m)) (answer : Label) : Prop :=
  let b := hashB σ m
  let k := kCnt σ m
  let padded := values++List.replicate (2^t-values.length) (0,0)
  let q := padded.foldl (slotsRead k N) (emptySlotStack k N t)
  let width := slotBits k N
  let pos := off+t*width
  let clocks := if L≤ b then 40 else 48
  ∀ c : Config w, c.pc=entry → HashTerminalData seed key c →
    (c.mem 45).toNat=b → (c.mem 46).toNat=L →
    42≤ base → SlotsAt c.mem base off width (q.1++[q.2]) → width≤ w →
    (c.mem 30).toNat=off → (c.mem 31).toNat=t → (c.mem 25).toNat=w →
    (c.mem 26).toNat=base → (c.mem 27).toNat=width → pos<2^w → base+pos/w+1<2^w →
    (c.mem 23).toNat=2^(k+1) → (c.mem 38).toNat=expBits σ m → (c.mem 44).toNat=flag.toNat →
    let d := run Q tape c clocks
    d.pc=ret ∧ d.mem 37=packedLabelWord w σ m (i+1) answer ∧ d.input=c.input ∧
    d.output=c.output ∧ d.coinPos=c.coinPos ∧ (∀ j∉({37,41}:Finset ℕ)∪Finset.range 17,d.mem j=c.mem j) ∧
    ∀ u≤ clocks,(run Q tape c u).written⊆c.written∪(({37,41}:Finset ℕ)∪Finset.range 17)

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainedGroupReturn -/
section
namespace ExactPatternStream.ImplementationProof
open CounterProof DynBrooks MachineProof SoundProof PackedRAM HashProof

def trainedGroupReturnCode (entry ret flagReg : ℕ) : Program :=
  (hashReturnPrepareOps flagReg).map Assignment.instr ++ uniformGroupReturnCode (entry+7) ret

def TrainedGroupReturn {σ m w L : ℕ} (Q : Program) (tape : ℕ→BitVec w) (entry ret flagReg i N base off g : ℕ)
    (key : List Bool) (values : List (ℕ×ℕ)) (flag : Bool) (t : ℕ)
    (seed : HSeed L (hashB σ m)) (answer : Label) : Prop :=
  let b := hashB σ m
  let k := kCnt σ m
  let padded := values++List.replicate (2^t-values.length) (0,0)
  let q := padded.foldl (slotsRead k N) (emptySlotStack k N t)
  let width := slotBits k N
  let pos := off+t*width
  let clocks := if L≤ b then 47 else 55
  ∀ c : Config w, c.pc=entry → HashTerminalData seed key c →
    (c.mem 46).toNat=levelBits σ m i → (c.mem 33).toNat=g → (c.mem 28).toNat=k →
    47≤ base → SlotsAt c.mem base off width (q.1++[q.2]) → width≤ w →
    (c.mem 30).toNat=off → (c.mem 31).toNat=t → (c.mem 25).toNat=w →
    (c.mem 26).toNat=base → (c.mem 27).toNat=width → pos<2^w → base+pos/w+1<2^w →
    (c.mem 23).toNat=2^(k+1) → (c.mem 38).toNat=expBits σ m → (c.mem flagReg).toNat=flag.toNat →
    let d := run Q tape c clocks
    d.pc=ret ∧ d.mem 37=packedLabelWord w σ m (i+1) answer ∧ d.input=c.input ∧
    d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (∀ j∉({37,41,44,45,46}:Finset ℕ)∪Finset.range 17,d.mem j=c.mem j) ∧
    ∀ u≤ clocks,(run Q tape c u).written⊆c.written∪(({37,41,44,45,46}:Finset ℕ)∪Finset.range 17)

end ExactPatternStream.ImplementationProof
end

/- Stage.EmittedRecordReturn -/
section
namespace ExactPatternStream.ImplementationProof
open CounterProof DynBrooks MachineProof SoundProof PackedRAM CompletenessProof HashProof GroupReader

def EmittedRecordReturn {σ w : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length) (j : ℕ)
    (pre post : Program) (ret : ℕ) (tape : ℕ→BitVec w) (base start : ℕ) : Prop :=
  let preReturn := pre++hashGuardedAlphaCode
  let Q := preReturn++trainedGroupReturnCode preReturn.length ret 44++post
  let L := lvl (seededBuild P T seed) j
  let D := lvl (seededBuild P T seed) (j+1)
  let n := T.length
  let m := P.length
  let k := kCnt σ m
  let bits := levelBits σ m L.i
  let h := countHashBits σ m L.i L.c
  let g := L.c+2
  let dt := Nat.clog 2 g
  let width := slotBits k n
  let u := packedLabelWord w σ m L.i L.u
  let v := packedLabelWord w σ m L.i L.v
  ∀ (S : List ParseTree) (A : List Bool) (parents : List ParseTree),
    (S=L.P ∧ A=L.AP ∧ parents=D.P) ∨ (S=L.T ∧ A=L.AT ∧ parents=D.T) →
    ∀ idx, (hit : idx< parents.length) →
      let G := counterChildLabels L S A idx
      let key := keyOf σ m L.i G
      let x := G.getD (L.c+1) default
      let q := (G.take (L.c+1)).foldl (alphaRead L.i L.u L.v) none
      let vals := payloadCounterInputs σ m L S A idx
      let padded := vals++List.replicate (2^dt-vals.length) (0,0)
      let stack := padded.foldl (slotsRead k n) (emptySlotStack k n dt)
      let slots := stack.1++[stack.2]
      ∀ (rs rh : Fin h→Bool) (tr : Fin g×Bool) (r t : Fin g) (done spare : Bool),
        let recordHead := counterRecordPrefix h bits L.c rs rh (fun z=> u.toNat.testBit z.val) (fun z=> v.toNat.testBit z.val) tr r t
        let bank := start+recordHead.length
        let foot := bank+(dt+1)*width
        let head := recordHead++counterFields width slots
        let next := alphaRead L.i L.u L.v q x
        let clock := 157+(if g*bits≤ hashB σ m then 47 else 55)
        ∀ a : Config w, a.pc=pre.length → HashTerminalData (levelSeed seed L.i (g*bits)) key a →
          PadParameters w k base bank width dt a →
          width≤ w → foot<2^w → base+foot/w+1<2^w →
          HeaderImage a base start (head++List.ofFn (counterAlphaFlags q done spare)) →
          a.mem 1=BitVec.ofNat w start → (a.mem 2).toNat=w → (a.mem 3).toNat=base →
          a.mem 10=BitVec.ofNat w dt → a.mem 34=BitVec.ofNat w (340*hashB σ m) →
          a.mem 35=BitVec.ofNat w (if L.i=0 then bigL σ m else 0) → (a.mem 36).toNat=bits →
          a.mem 37=packedLabelWord w σ m L.i x → (a.mem 39).toNat=σ → (a.mem 40).toNat=L.i →
          (a.mem 33).toNat=g → (a.mem 38).toNat=expBits σ m →
          let d := run Q tape a clock
          d.pc=ret ∧ d.mem 37=packedLabelWord w σ m (j+1) parents[idx].label ∧
          HeaderImage d base start (head++List.ofFn (counterAlphaFlags next done spare)) ∧
          (∀ z,z< foot ∨ foot+5≤ z → readBit d.mem base z=readBit a.mem base z) ∧
          d.input=a.input ∧ d.output=a.output ∧ d.coinPos=a.coinPos ∧
          ∀ s≤ clock,(run Q tape a s).written⊆a.written∪
            (putFieldCells base foot w∪Finset.range 48)

end ExactPatternStream.ImplementationProof
end

/- Stage.RecordPaddingHandoff -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM

def savePaddingOps : List Assignment :=
  [⟨.or,42,34,34⟩,⟨.or,43,35,35⟩,⟨.or,44,7,7⟩,⟨.or,45,8,8⟩,⟨.or,47,1,1⟩]

def restorePaddingOps : List Assignment :=
  [⟨.or,7,44,44⟩,⟨.or,8,45,45⟩,⟨.or,1,47,47⟩,⟨.or,2,25,25⟩,
   ⟨.or,3,26,26⟩,⟨.or,10,31,31⟩,⟨.or,34,42,42⟩,⟨.or,35,43,43⟩]

def guardedPaddingCode (entry : ℕ) : Program :=
  savePaddingOps.map Assignment.instr++recordPaddingCode (entry+5)++restorePaddingOps.map Assignment.instr

structure GuardedPaddingAt (Q : Program) (entry : ℕ) : Prop where
  save : ∀ j<5,Q[entry+j]?=savePaddingOps[j]?.map Assignment.instr
  pad : RecordPaddingAt Q (entry+5)
  restore : ∀ j<8,Q[entry+132+j]?=restorePaddingOps[j]?.map Assignment.instr

end ExactPatternStream.CounterProof
end

/- Stage.GuardedRecordPadding -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM

structure PaddingRecordExit {w : ℕ} (a d : Config w) (entry k base start bank width depth : ℕ) (image : List Bool) : Prop where
  pc : d.pc=entry+140
  record : HeaderImage d base start image
  outside : ∀ j,j< bank ∨ bank+depth*width+width≤ j → readBit d.mem base j=readBit a.mem base j
  params : PadParameters w k base bank width depth d
  input : d.input=a.input
  output : d.output=a.output
  coin : d.coinPos=a.coinPos
  hashLeft : d.mem 7=a.mem 7
  hashRight : d.mem 8=a.mem 8
  pointer : d.mem 1=a.mem 1
  word : (d.mem 2).toNat=w
  heap : (d.mem 3).toNat=base
  height : (d.mem 10).toNat=depth
  scale : d.mem 34=a.mem 34
  root : d.mem 35=a.mem 35
  saved : ∀ x∈({33,36,37,38,39,40,41}:Finset ℕ),d.mem x=a.mem x

end ExactPatternStream.CounterProof
end

/- Stage.EmittedRecordClose -/
section
namespace ExactPatternStream.ImplementationProof
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000
open CounterProof DynBrooks MachineProof SoundProof PackedRAM CompletenessProof HashProof GroupReader

def EmittedRecordClose {σ w : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length) (j : ℕ)
    (pre post : Program) (ret : ℕ) (tape : ℕ→BitVec w) (base start : ℕ) : Prop :=
  let prePad := pre++guardedPaddingCode pre.length
  let preReturn := prePad++hashGuardedAlphaCode
  let Q := preReturn++trainedGroupReturnCode preReturn.length ret 44++post
  let L := lvl (seededBuild P T seed) j
  let D := lvl (seededBuild P T seed) (j+1)
  let n := T.length
  let m := P.length
  let k := kCnt σ m
  let bits := levelBits σ m L.i
  let h := countHashBits σ m L.i L.c
  let g := L.c+2
  let dt := Nat.clog 2 g
  let width := slotBits k n
  let u := packedLabelWord w σ m L.i L.u
  let v := packedLabelWord w σ m L.i L.v
  ∀ (S : List ParseTree) (A : List Bool) (parents : List ParseTree),
    (S=L.P ∧ A=L.AP ∧ parents=D.P) ∨ (S=L.T ∧ A=L.AT ∧ parents=D.T) →
    ∀ idx, (hit : idx< parents.length) →
      let G := counterChildLabels L S A idx
      let key := keyOf σ m L.i G
      let x := G.getD (L.c+1) default
      let q := (G.take (L.c+1)).foldl (alphaRead L.i L.u L.v) none
      let vals := payloadCounterInputs σ m L S A idx
      let realStack := vals.foldl (slotsRead k n) (emptySlotStack k n dt)
      let oldSlots := realStack.1++[realStack.2]
      let padded := vals++List.replicate (2^dt-vals.length) (0,0)
      let stack := padded.foldl (slotsRead k n) (emptySlotStack k n dt)
      let slots := stack.1++[stack.2]
      ∀ (rs rh : Fin h→Bool) (tr : Fin g×Bool) (r t : Fin g) (done spare : Bool),
        let recordHead := counterRecordPrefix h bits L.c rs rh (fun z=> u.toNat.testBit z.val) (fun z=> v.toNat.testBit z.val) tr r t
        let bank := start+recordHead.length
        let foot := bank+(dt+1)*width
        let oldHead := recordHead++counterFields width oldSlots
        let head := recordHead++counterFields width slots
        let next := alphaRead L.i L.u L.v q x
        ∀ a : Config w, a.pc=pre.length → HashTerminalData (levelSeed seed L.i (g*bits)) key a →
          PadParameters w k base bank width dt a →
          foot<2^w → base+foot/w+1<2^w →
          HeaderImage a base start (oldHead++List.ofFn (counterAlphaFlags q done spare)) →
          a.mem 1=BitVec.ofNat w start → a.mem 34=BitVec.ofNat w (340*hashB σ m) →
          a.mem 35=BitVec.ofNat w (if L.i=0 then bigL σ m else 0) → (a.mem 36).toNat=bits →
          a.mem 37=packedLabelWord w σ m L.i x → (a.mem 39).toNat=σ → (a.mem 40).toNat=L.i →
          (a.mem 33).toNat=g → (a.mem 38).toNat=expBits σ m →
          ∃ clock : ℕ,let d := run Q tape a clock
          d.pc=ret ∧ d.mem 37=packedLabelWord w σ m (j+1) parents[idx].label ∧
          HeaderImage d base start (head++List.ofFn (counterAlphaFlags next done spare)) ∧
          (∀ z,z< bank ∨ foot+5≤ z → readBit d.mem base z=readBit a.mem base z) ∧
          d.input=a.input ∧ d.output=a.output ∧ d.coinPos=a.coinPos ∧
          ∀ s≤ clock,(run Q tape a s).written⊆a.written∪
            (stackSpan w base bank (bank+dt*width)∪(putFieldCells base foot w∪Finset.range 48))

end ExactPatternStream.ImplementationProof
end

/- Stage.ShortEmittedClose -/
section
namespace ExactPatternStream.ImplementationProof
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000
open CounterProof DynBrooks MachineProof SoundProof PackedRAM CompletenessProof HashProof GroupReader

def ShortEmittedClose {σ w : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length) (j : ℕ)
    (pre post : Program) (ret : ℕ) (tape : ℕ→BitVec w) (base start : ℕ) : Prop :=
  let preClose := pre++shortRecordCallCode pre.length
  let prePad := preClose++guardedPaddingCode preClose.length
  let preReturn := prePad++hashGuardedAlphaCode
  let Q := preReturn++trainedGroupReturnCode preReturn.length ret 44++post
  let L := lvl (seededBuild P T seed) j
  let D := lvl (seededBuild P T seed) (j+1)
  let n := T.length
  let m := P.length
  let k := kCnt σ m
  let bits := levelBits σ m L.i
  let h := countHashBits σ m L.i L.c
  let g := L.c+2
  let dt := Nat.clog 2 g
  let width := slotBits k n
  let u := packedLabelWord w σ m L.i L.u
  let v := packedLabelWord w σ m L.i L.v
  ∀ (S : List ParseTree) (A : List Bool) (parents : List ParseTree),
    (S=L.P ∧ A=L.AP ∧ parents=D.P) ∨ (S=L.T ∧ A=L.AT ∧ parents=D.T) →
    ∀ idx, (hit : idx< parents.length) →
      let G := counterChildLabels L S A idx
      let key := keyOf σ m L.i G
      let x := G.getD (L.c+1) default
      let q := (G.take (L.c+1)).foldl (alphaRead L.i L.u L.v) none
      let vals := payloadCounterInputs σ m L S A idx
      let realStack := (vals.take (g-1)).foldl (slotsRead k n) (emptySlotStack k n dt)
      let oldSlots := realStack.1++[realStack.2]
      let padded := vals++List.replicate (2^dt-vals.length) (0,0)
      let stack := padded.foldl (slotsRead k n) (emptySlotStack k n dt)
      let slots := stack.1++[stack.2]
      ∀ (rs rh : Fin h→Bool) (tr : Fin g×Bool) (r t : Fin g) (done spare : Bool),
        let recordHead := counterRecordPrefix h bits L.c rs rh (fun z=> u.toNat.testBit z.val) (fun z=> v.toNat.testBit z.val) tr r t
        let bank := start+recordHead.length
        let foot := bank+(dt+1)*width
        let oldHead := recordHead++counterFields width oldSlots
        let head := recordHead++counterFields width slots
        let next := alphaRead L.i L.u L.v q x
        g*bits≤ hashB σ m → ∀ a : Config w, a.pc=pre.length →
          (a.mem 41).toNat=(BitVec.ofBoolListBE (keyOf σ m L.i (G.take (g-1)))).toNat →
          (a.mem 46).toNat=bits →
          PadParameters w k base bank width dt a →
          foot<2^w → base+foot/w+1<2^w →
          HeaderImage a base start (oldHead++List.ofFn (counterAlphaFlags q done spare)) →
          a.mem 1=BitVec.ofNat w start → a.mem 34=BitVec.ofNat w (340*hashB σ m) →
          a.mem 35=BitVec.ofNat w (if L.i=0 then bigL σ m else 0) → (a.mem 36).toNat=bits →
          a.mem 37=packedLabelWord w σ m L.i x → (a.mem 39).toNat=σ → (a.mem 40).toNat=L.i →
          (a.mem 33).toNat=g → (a.mem 38).toNat=expBits σ m →
          ∃ clock : ℕ,let d := run Q tape a clock
          d.pc=ret ∧ d.mem 37=packedLabelWord w σ m (j+1) parents[idx].label ∧
          HeaderImage d base start (head++List.ofFn (counterAlphaFlags next done spare)) ∧
          (∀ z,z< bank ∨ foot+5≤ z → readBit d.mem base z=readBit a.mem base z) ∧
          d.input=a.input ∧ d.output=a.output ∧ d.coinPos=a.coinPos ∧
          ∀ s≤ clock,(run Q tape a s).written⊆a.written∪
            (stackSpan w base bank (bank+dt*width)∪(putFieldCells base foot w∪Finset.range 48))

end ExactPatternStream.ImplementationProof
end

/- Stage.ShortPersistentClose -/
section
namespace ExactPatternStream.ImplementationProof
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000
open CounterProof DynBrooks MachineProof SoundProof PackedRAM CompletenessProof HashProof GroupReader

def PersistentShortClose {σ w : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length) (j : ℕ)
    (pre post : Program) (ret : ℕ) (tape : ℕ→BitVec w) (base start : ℕ) : Prop :=
  let preChild := pre++readShortBank++[.bor 46 36 36]
  let preClose := preChild++shortRecordCallCode preChild.length
  let prePad := preClose++guardedPaddingCode preClose.length
  let preReturn := prePad++hashGuardedAlphaCode
  let Q := preReturn++trainedGroupReturnCode preReturn.length ret 44++post
  let L := lvl (seededBuild P T seed) j
  let D := lvl (seededBuild P T seed) (j+1)
  let n := T.length
  let m := P.length
  let k := kCnt σ m
  let bits := levelBits σ m L.i
  let h := countHashBits σ m L.i L.c
  let g := L.c+2
  let dt := Nat.clog 2 g
  let width := slotBits k n
  let u := packedLabelWord w σ m L.i L.u
  let v := packedLabelWord w σ m L.i L.v
  ∀ (S : List ParseTree) (A : List Bool) (parents : List ParseTree),
    (S=L.P ∧ A=L.AP ∧ parents=D.P) ∨ (S=L.T ∧ A=L.AT ∧ parents=D.T) →
    ∀ idx, (hit : idx< parents.length) →
      let G := counterChildLabels L S A idx
      let key := keyOf σ m L.i G
      let x := G.getD (L.c+1) default
      let q := (G.take (L.c+1)).foldl (alphaRead L.i L.u L.v) none
      let vals := payloadCounterInputs σ m L S A idx
      let realStack := (vals.take (g-1)).foldl (slotsRead k n) (emptySlotStack k n dt)
      let oldSlots := realStack.1++[realStack.2]
      let padded := vals++List.replicate (2^dt-vals.length) (0,0)
      let stack := padded.foldl (slotsRead k n) (emptySlotStack k n dt)
      let slots := stack.1++[stack.2]
      ∀ (rs rh : Fin h→Bool) (tr : Fin g×Bool) (r t : Fin g) (done spare : Bool),
        let oldKey := keyOf σ m L.i (G.take (g-1))
        let stored := shortBankImage rh (g*bits) (BitVec.ofBoolListBE oldKey).toNat
        let recordHead := counterRecordPrefix h bits L.c rs stored (fun z=> u.toNat.testBit z.val) (fun z=> v.toNat.testBit z.val) tr r t
        let bank := start+recordHead.length
        let foot := bank+(dt+1)*width
        let oldHead := recordHead++counterFields width oldSlots
        let head := recordHead++counterFields width slots
        let next := alphaRead L.i L.u L.v q x
        g*bits≤ hashB σ m → ∀ a : Config w, a.pc=pre.length →
          PadParameters w k base bank width dt a →
          foot<2^w → base+foot/w+1<2^w →
          HeaderImage a base start (oldHead++List.ofFn (counterAlphaFlags q done spare)) →
          a.mem 1=BitVec.ofNat w start → a.mem 34=BitVec.ofNat w (340*hashB σ m) →
          a.mem 35=BitVec.ofNat w (if L.i=0 then bigL σ m else 0) → (a.mem 36).toNat=bits →
          a.mem 37=packedLabelWord w σ m L.i x → (a.mem 39).toNat=σ → (a.mem 40).toNat=L.i →
          (a.mem 33).toNat=g → (a.mem 38).toNat=expBits σ m →
          ∃ clock : ℕ,let d := run Q tape a clock
          d.pc=ret ∧ d.mem 37=packedLabelWord w σ m (j+1) parents[idx].label ∧
          HeaderImage d base start (head++List.ofFn (counterAlphaFlags next done spare)) ∧
          (∀ z,z< bank ∨ foot+5≤ z → readBit d.mem base z=readBit a.mem base z) ∧
          d.input=a.input ∧ d.output=a.output ∧ d.coinPos=a.coinPos ∧
          ∀ s≤ clock,(run Q tape a s).written⊆a.written∪
            (stackSpan w base bank (bank+dt*width)∪(putFieldCells base foot w∪Finset.range 48))

end ExactPatternStream.ImplementationProof
end

/- Stage.SweepPassRestart -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof GroupReader HashProof CounterProof PackedRAM SoundProof

def sweepParentFlag : List Assignment := [⟨.one,22,0,0⟩,⟨.and,44,37,22⟩]

def sweepRestartCode (shadow : ℕ) : Program :=
  (copyBank shadow 0 37).map Assignment.instr ++ shortGroupStart ++ sweepParentFlag.map Assignment.instr

end ExactPatternStream.ImplementationProof
end

/- Stage.SweepPassShortGroup -/
section
namespace ExactPatternStream.ImplementationProof
open CounterProof DynBrooks MachineProof SoundProof PackedRAM CompletenessProof HashProof GroupReader
set_option maxRecDepth 15000
set_option maxHeartbeats 900000

structure ShortGroupTrace (w σ m n : ℕ) (L : Level) where
  children : List Label
  values : List (ℕ×ℕ)
  seed : Fin (countHashBits σ m L.i L.c)→Bool
  spareHash : Fin (countHashBits σ m L.i L.c)→Bool
  trigger : TriggerState L.c
  residue : Fin (L.c+2)
  countdown : Fin (L.c+2)
  done : Bool
  spare : Bool

namespace ShortGroupTrace
variable {w σ m n : ℕ} {L : Level} (g : ShortGroupTrace w σ m n L)

def front (atSlot : ℕ) :=
  let bits:=levelBits σ m L.i
  let work:=shortBankImage g.spareHash ((L.c+2)*bits) (BitVec.ofBoolListBE (keyOf σ m L.i (g.children.take atSlot))).toNat
  counterRecordPrefix (countHashBits σ m L.i L.c) bits L.c g.seed work
    (fun j=>(packedLabelWord w σ m L.i L.u).toNat.testBit j.val) (fun j=>(packedLabelWord w σ m L.i L.v).toNat.testBit j.val)
    g.trigger g.residue g.countdown

def image (atSlot : ℕ) :=
  let k:=kCnt σ m
  let depth:=Nat.clog 2 (L.c+2)
  let stack:=(g.values.take atSlot).foldl (slotsRead k n) (emptySlotStack k n depth)
  let pred:=(g.children.take atSlot).foldl (alphaRead L.i L.u L.v) none
  g.front atSlot++counterFields (slotBits k n) (stack.1++[stack.2])++List.ofFn (counterAlphaFlags pred g.done g.spare)

def bank (start : ℕ) := start+(g.front 0).length

def foot (start : ℕ) := g.bank start+(Nat.clog 2 (L.c+2)+1)*slotBits (kCnt σ m) n

structure Ready (base start atSlot : ℕ) (a : Config w) : Prop where
  image : HeaderImage a base start (g.image atSlot)
  row : ShortBankArgs a σ m L.i L.c base start (levelBits σ m L.i)
  stack : PadParameters w (kCnt σ m) base (g.bank start) (slotBits (kCnt σ m) n) (Nat.clog 2 (L.c+2)) a
  exponent : (a.mem 38).toNat=expBits σ m
  alphabet : (a.mem 39).toNat=σ
  level : (a.mem 40).toNat=L.i

def exit (base start next pc : ℕ) (a b : Config w) : Prop :=
  b.pc=pc ∧ g.Ready base start next b ∧
  (∀ z,z< start ∨ g.foot start+5≤ z → readBit b.mem base z=readBit a.mem base z) ∧
  b.input=a.input ∧ b.output=a.output ∧ b.coinPos=a.coinPos ∧
  (∀ z,48≤ z → z< base → b.mem z=a.mem z)

def finishes (Q : Program) (tape : ℕ→BitVec w) (base start pos pc : ℕ) (a : Config w) : Prop :=
  let bank:=g.bank start
  let root:=bank+Nat.clog 2 (L.c+2)*slotBits (kCnt σ m) n
  let h:=countHashBits σ m L.i L.c
  let area:=stackSpan w base bank root∪(putFieldCells base (g.foot start) w∪(putFieldCells base (start+h) w∪Finset.range 48))
  ∃ tm,g.exit base start ((pos%(L.c+2))+1) pc a (run Q tape a tm) ∧
    ∀ t≤ tm,(run Q tape a t).written⊆a.written∪area

end ShortGroupTrace

def sweepShortAbsorb (entry : ℕ) : Program :=
  readShortBank++alphaRecordCallCode++shortRecordCallCode (entry+192)++saveShortBank

end ExactPatternStream.ImplementationProof
end

/- Stage.SweepPassMarker -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks SoundProof PackedRAM

def sweepMarkerOps : List Assignment :=
  [⟨.one,8,0,0⟩,⟨.xor,7,8,8⟩] ++ eqOps 7 40 7 ++
  [⟨.sub,9,36,8⟩,⟨.shl,9,8,9⟩,⟨.add,37,39,8⟩,⟨.sub,37,37,9⟩,⟨.mul,37,37,7⟩,
   ⟨.add,37,37,9⟩,⟨.sub,150,150,8⟩,⟨.sub,151,150,8⟩]

end ExactPatternStream.MachineProof
end

/- Stage.SweepPassMarkerRun -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks SoundProof PackedRAM

def sweepMarkerCells : Finset ℕ := {7,8,9,37,150,151}

def sweepMarkerPrefix (entry : ℕ) (absorb : Program) : Program :=
  sweepMarkerOps.map Assignment.instr ++ [.bltz 151 (entry+15+absorb.length)] ++ absorb ++ [.jmp entry]

structure MarkerEffect {w : ℕ} (base first stop : ℕ) (area : Finset ℕ) (a b : Config w) : Prop where
  bits : ∀ j,j< first ∨ stop≤ j → readBit b.mem base j=readBit a.mem base j
  registers : ∀ j,60≤ j → j< base → j≠150 → j≠151 → (j<408 ∨ 456≤ j) → b.mem j=a.mem j
  input : b.input=a.input
  output : b.output=a.output
  coins : b.coinPos=a.coinPos
  writes : b.written⊆a.written∪area

set_option maxRecDepth 8000

end ExactPatternStream.MachineProof
end

/- Stage.SweepPassShortMarkers -/
section
namespace ExactPatternStream.ImplementationProof
open CounterProof DynBrooks MachineProof SoundProof PackedRAM CompletenessProof HashProof GroupReader

set_option maxRecDepth 12000
set_option maxHeartbeats 900000

def shortMarkerMemory {w σ m n : ℕ} {L : Level} (group : ShortGroupTrace w σ m n L)
    (base start pos : ℕ) (mem : ℕ→BitVec w) := group.Ready base start (pos%(L.c+2)) ⟨0,mem,[],0,[],∅⟩

def shortMarkerArena {w σ m n : ℕ} {L : Level} (group : ShortGroupTrace w σ m n L) (base start : ℕ) :=
  let bank:=group.bank start
  let root:=bank+Nat.clog 2 (L.c+2)*slotBits (kCnt σ m) n
  let h:=countHashBits σ m L.i L.c
  sweepMarkerCells∪(stackSpan w base bank root∪(putFieldCells base (group.foot start) w∪(putFieldCells base (start+h) w∪Finset.range 48)))

end ExactPatternStream.ImplementationProof
end

/- Stage.SweepPassShortCode -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof CounterProof HashProof

def sweepShortCloseCode (entry : ℕ) : Program :=
  (copyBank 0 408 37).map Assignment.instr ++ readShortBank ++ [.bor 46 36 36] ++
  shortRecordCallCode (entry+68) ++ guardedPaddingCode (entry+212) ++ hashGuardedAlphaCode ++
  trainedGroupReturnCode (entry+509) (entry+599) 44 ++ sweepRestartCode 408

def sweepShortPartialReturn (ret : ℕ) : Program := [.bor 21 152 152,.sub 22 22 22,.jmp ret]
def sweepShortParentReturn (ret : ℕ) : Program := [.bor 21 152 152,.jmp ret]

def sweepShortEvaluator (entry ret : ℕ) : Program :=
  sweepDispatchCode (entry+340) (entry+1483) (entry+718) ++
  sweepShortAbsorb (entry+340) ++ sweepShortPartialReturn ret ++
  sweepShortAbsorb (entry+718) ++ sweepMarkerPrefix (entry+1093) (sweepShortAbsorb (entry+1107)) ++
  sweepShortCloseCode (entry+1483) ++ sweepShortParentReturn ret

set_option maxRecDepth 16000

end ExactPatternStream.ImplementationProof
end

/- Stage.LongGroupTrace -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof SoundProof GroupReader

structure LongGroupTrace (w σ m n : ℕ) (L : Level) where
  children : List Label
  values : List (ℕ×ℕ)
  seed : HSeed ((L.c+2)*levelBits σ m L.i) (hashB σ m)
  trigger : TriggerState L.c
  residue : Fin (L.c+2)
  countdown : Fin (L.c+2)
  done : Bool
  spare : Bool

namespace LongGroupTrace
variable {w σ m n : ℕ} {L : Level} (g : LongGroupTrace w σ m n L)
noncomputable def row:= (List.ofFn g.seed).map (fun z=>(z.1.val,z.2.val))

def pred (pos : ℕ):=(g.children.take pos).foldl (alphaRead L.i L.u L.v) none

def slots (pos : ℕ):=
  let k:=kCnt σ m
  let state:=(g.values.take pos).foldl (slotsRead k n) (emptySlotStack k n (Nat.clog 2 (L.c+2)))
  state.1++[state.2]

noncomputable def front (work : Fin (countHashBits σ m L.i L.c)→Bool) :=
  counterRecordPrefix (countHashBits σ m L.i L.c) (levelBits σ m L.i) L.c (counterRecordSeed g.seed) work
    (fun j=>(packedLabelWord w σ m L.i L.u).toNat.testBit j.val) (fun j=>(packedLabelWord w σ m L.i L.v).toNat.testBit j.val)
    g.trigger g.residue g.countdown

noncomputable def bank (start : ℕ):=start+(g.front (fun _=> false)).length
noncomputable def foot (start : ℕ):=g.bank start+(Nat.clog 2 (L.c+2)+1)*slotBits (kCnt σ m) n

noncomputable def image (work : Fin (countHashBits σ m L.i L.c)→Bool) (pos : ℕ) :=
  g.front work++(counterFields (slotBits (kCnt σ m) n) (g.slots pos)++List.ofFn (counterAlphaFlags (g.pred pos) g.done g.spare))

structure Ready (base start pos : ℕ) (a : Config w) : Prop where
  image : ∃ work,HeaderImage a base start (g.image work pos)
  parked : ParkedChild a σ m L.i L.c base start g.row (g.children.take pos)
  stack : PadParameters w (kCnt σ m) base (g.bank start) (slotBits (kCnt σ m) n) (Nat.clog 2 (L.c+2)) a
  ptr : a.mem 1=BitVec.ofNat w start
  ww : (a.mem 2).toNat=w
  baseReg : (a.mem 3).toNat=base
  depth : a.mem 10=BitVec.ofNat w (Nat.clog 2 (L.c+2))
  count : a.mem 12=BitVec.ofNat w L.c
  prime : (a.mem 32).toNat=hashPrime (hashB σ m)
  arity : (a.mem 33).toNat=L.c+2
  scale : a.mem 34=BitVec.ofNat w (340*hashB σ m)
  root : a.mem 35=BitVec.ofNat w (if L.i=0 then bigL σ m else 0)
  bits : (a.mem 36).toNat=levelBits σ m L.i
  exp : (a.mem 38).toNat=expBits σ m
  alphabet : (a.mem 39).toNat=σ
  level : (a.mem 40).toNat=L.i

def rowRegs : Finset ℕ:={1,2,3,10,12,23,25,26,27,28,30,31,32,33,34,35,36,38,39,40}

noncomputable def cells (base start save : ℕ):=
  let root:=g.bank start+Nat.clog 2 (L.c+2)*slotBits (kCnt σ m) n
  longChildCells w σ m L.i L.c base start save (g.bank start) root (g.foot start)

def exit (base start save next pc : ℕ) (a b : Config w) : Prop:=
  b.pc=pc ∧ g.Ready base start next b ∧
    b.mem 44=MachineProof.bitWord w (counterAlphaFlags (g.pred next) g.done g.spare 2) ∧
    (∀ l,l< start ∨ g.foot start+5≤ l → readBit b.mem base l=readBit a.mem base l) ∧
    b.input=a.input ∧ b.output=a.output ∧ b.coinPos=a.coinPos ∧
    (∀ r,60≤ r → r< base → (r< save ∨ save+48≤ r) → b.mem r=a.mem r) ∧
    (∀ r<41,b.mem r=a.mem r)

def finishes (Q : Program) (ω : ℕ→BitVec w) (base start save pos pc : ℕ) (a : Config w) : Prop:=
  ∃ tm,g.exit base start save ((pos%(L.c+2))+1) pc a (run Q ω a tm) ∧
    ∀ u≤ tm,(run Q ω a u).written⊆a.written∪g.cells base start save
end LongGroupTrace

end ExactPatternStream.ImplementationProof
end

/- Stage.LongGroupAbsorb -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof SoundProof CompletenessProof GroupReader
set_option maxRecDepth 8000
set_option maxHeartbeats 1300000
attribute [local irreducible] DynBrooks.run

def longGroupAbsorb (save entry : ℕ) := LongChildBody save entry++(copyBank save 0 41).map Assignment.instr

def LongGroupAbsorbSpec {σ w : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length) (j : ℕ)
    (pre post : Program) (ω : ℕ→BitVec w) (base start save : ℕ) : Prop :=
    let Q:=pre++longGroupAbsorb save pre.length++post
    let L:=lvl (seededBuild P T seed) j
    let g:=L.c+2
    let nextPC:=pre.length+966
    ∀ (S : List ParseTree) (A : List Bool), (S=L.P ∧ A=L.AP) ∨ (S=L.T ∧ A=L.AT) →
    let Z:=payload S A L.i L.w L.u L.c L.v
    ∀ (idx p : ℕ) (valid : p< Z.length) (group : LongGroupTrace w σ P.length T.length L),
    let ix:=p%g
    let x:=streamChildLabel Z p valid
    p/g=idx → group.children=counterChildLabels L S A idx → group.values=payloadCounterInputs σ P.length L S A idx →
    ChildProjectionFits w σ P.length L.i L.c base start →
    childProjectionEnd σ P.length L.i L.c start≤ start+2*countHashBits σ P.length L.i L.c →
    group.foot start<2^w → base+group.foot start/w+1<2^w →
    ∀ a : Config w,a.pc=pre.length → group.Ready base start ix a →
    a.mem 37=packedLabelWord w σ P.length L.i x →
    group.finishes Q ω base start save p nextPC a

end ExactPatternStream.ImplementationProof
end

/- Stage.LongChildHashFinish -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM SoundProof ImplementationProof
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

def longChildHashFinishCode (entry : ℕ) :=
  scannedCallbackCode entry++resumeLabelCode++projectionHashReturnCode (entry+100)

end ExactPatternStream.HashProof
end

/- Stage.LongChildProtectedFinish -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM ImplementationProof SoundProof

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

def longDigestCall (save entry : ℕ) := childBankCopy 0 save ++ longChildHashFinishCode (entry+48) ++
  (copyBank save 0 41).map Assignment.instr

end ExactPatternStream.HashProof
end

/- Stage.LongChildPublish -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof GroupReader CounterProof SoundProof

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

def publishClosedRoot : Program := (stackRootReadOps 30 31).map Assignment.instr ++
  getFieldCode ++ parentPublishOps.map Assignment.instr

def longPublishCode (entry save : ℕ) : Program := recordPaddingCode entry ++
  [.bor 44 (save+44) (save+44)] ++ publishClosedRoot ++ shortResetTail ++ [.one 22]

end ExactPatternStream.ImplementationProof
end

/- Stage.LongChildClose -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof SoundProof CompletenessProof GroupReader
set_option maxRecDepth 9000
set_option maxHeartbeats 1500000
attribute [local irreducible] DynBrooks.run

def longCloseCode (save entry : ℕ) := longDigestCall save entry++longPublishCode (entry+896) save++[Instr.bor 21 (save+21) (save+21)]

def LongClosedResult {w σ m i c base start : ℕ} (Q : Program) (ω : ℕ→BitVec w) (a : Config w)
    (entry save width dt k n bank root : ℕ) (parent : Label) (seed : Fin (countHashBits σ m i c)→Bool)
    (u v : Fin (levelBits σ m i)→Bool) (tr : TriggerState c) (rr t : Fin (c+2)) (done spare : Bool) : Prop :=
    let fresh:=emptySlotStack k n dt
    let R:=(Finset.Ico save (save+48)∪childProjectionCells w σ m i c base start)∪
      ((stackSpan w base bank root∪{32,34,35})∪(Finset.range 48∪putFieldCells base root w))
    ∃ clocks,let z:=run Q ω a clocks
      ∃ work : Fin (countHashBits σ m i c)→Bool,
        z.pc=entry+1093 ∧ z.mem 37=packedLabelWord w σ m (i+1) parent ∧
        z.mem 21=a.mem 21 ∧ z.mem 22=1 ∧ z.mem 44=MachineProof.bitWord w (alphaOf parent) ∧
        HeaderImage z base start (counterRecordPrefix _ _ c seed work u v tr rr t++
          (counterFields width (fresh.1++[fresh.2])++List.ofFn (counterAlphaFlags none done spare))) ∧
        (∀ l,l< start ∨ root+width+3≤ l → readBit z.mem base l=readBit a.mem base l) ∧
        z.input=a.input ∧ z.output=a.output ∧ z.coinPos=a.coinPos ∧
        (∀ l,60≤ l → l< base → (l< save ∨ save+48≤ l) → z.mem l=a.mem l) ∧
        (∀ l<48,z.mem (save+l)=a.mem l) ∧
        ∀ t≤ clocks,(run Q ω a t).written⊆a.written∪R

end ExactPatternStream.ImplementationProof
end

/- Stage.LongGroupClose -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof SoundProof CompletenessProof GroupReader
set_option maxRecDepth 10000
set_option maxHeartbeats 1400000
attribute [local irreducible] DynBrooks.run

namespace LongGroupTrace
variable {w σ m n : ℕ} {L : Level} (g : LongGroupTrace w σ m n L)

noncomputable def closeCells (base start save : ℕ):=
  let root:=g.bank start+Nat.clog 2 (L.c+2)*slotBits (kCnt σ m) n
  (Finset.Ico save (save+48)∪childProjectionCells w σ m L.i L.c base start)∪
    ((stackSpan w base (g.bank start) root∪{32,34,35})∪(Finset.range 48∪putFieldCells base root w))

def closed (base start save endPC : ℕ) (parent : Label) (a z : Config w) : Prop :=
  z.pc=endPC ∧ z.mem 37=packedLabelWord w σ m (L.i+1) parent ∧ z.mem 21=a.mem 21 ∧
  z.mem 22=1 ∧ z.mem 44=MachineProof.bitWord w (alphaOf parent) ∧
  (∃ work,HeaderImage z base start (g.image work 0)) ∧
  (∀ l,l< start ∨ g.foot start+3≤ l → readBit z.mem base l=readBit a.mem base l) ∧
  z.input=a.input ∧ z.output=a.output ∧ z.coinPos=a.coinPos ∧
  (∀ l,60≤ l → l< base → (l< save ∨ save+48≤ l) → z.mem l=a.mem l) ∧
  (∀ l<48,z.mem (save+l)=a.mem l)

def closes (Q : Program) (ω : ℕ→BitVec w) (base start save endPC : ℕ) (parent : Label) (a : Config w) : Prop :=
  ∃ t,g.closed base start save endPC parent a (run Q ω a t) ∧
    ∀ u≤ t,(run Q ω a u).written⊆a.written∪g.closeCells base start save
end LongGroupTrace

def LongGroupCloseSpec {σ w : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length) (j : ℕ)
    (pre post : Program) (ω : ℕ→BitVec w) (base start save : ℕ) : Prop :=
    let L:=lvl (seededBuild P T seed) j
    let D:=lvl (seededBuild P T seed) (j+1)
    let g:=L.c+2
    let labelWidth:=levelBits σ P.length L.i
    let width:=slotBits (kCnt σ P.length) T.length
    let Q:=pre++longCloseCode save pre.length++post
    let endPC:=pre.length+1093
    ∀ (S : List ParseTree) (A : List Bool) (parents : List ParseTree),
    (S=L.P ∧ A=L.AP ∧ parents=D.P) ∨ (S=L.T ∧ A=L.AT ∧ parents=D.T) →
    ∀ (idx : ℕ) (emitted : idx< parents.length) (group : LongGroupTrace w σ P.length T.length L),
    let parent:=(parents[idx]'emitted).label
    group.children=counterChildLabels L S A idx → group.values=payloadCounterInputs σ P.length L S A idx →
    group.seed=levelSeed seed L.i (g*labelWidth) →
    ChildProjectionFits w σ P.length L.i L.c base start → hashB σ P.length< g*labelWidth →
    childProjectionEnd σ P.length L.i L.c start≤ start+2*countHashBits σ P.length L.i L.c →
    width+3≤ w → 2*max 1 g<2^w → group.foot start<2^w → base+group.foot start/w+1<2^w →
    ∀ (a : Config w) (x : Label),a.pc=pre.length → group.Ready base start g a →
    a.mem 37=packedLabelWord w σ P.length L.i x →
    a.mem 44=MachineProof.bitWord w (counterAlphaFlags (group.pred g) group.done group.spare 2) →
    group.closes Q ω base start save endPC parent a

end ExactPatternStream.ImplementationProof
end

/- Stage.LongGroupRearm -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof SoundProof CompletenessProof GroupReader
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
attribute [local irreducible] DynBrooks.run

def stashLongParent (save : ℕ) : List Assignment:=[⟨.or,save+46,37,37⟩,⟨.or,save+47,44,44⟩]
def returnLongParent (save : ℕ) : List Assignment:=
  [⟨.or,21,save+21,save+21⟩,⟨.one,22,0,0⟩,⟨.or,37,save+46,save+46⟩,⟨.or,44,save+47,save+47⟩]

def longRearmCode (save entry : ℕ) :=
  (stashLongParent save).map Assignment.instr++(copyBank save 0 41).map Assignment.instr++
  scannedFreshGroupCode (entry+43)++(returnLongParent save).map Assignment.instr

namespace LongGroupTrace
variable {w σ m n : ℕ} {L : Level} (g : LongGroupTrace w σ m n L)

def rearmed (base start save pc : ℕ) (a z : Config w) : Prop:=
  z.pc=pc ∧ (∃ work,HeaderImage z base start (g.image work 0)) ∧
  ParkedChild z σ m L.i L.c base start g.row [] ∧ z.mem 37=a.mem 37 ∧
  z.mem 21=a.mem 21 ∧ z.mem 22=1 ∧ z.mem 44=a.mem 44 ∧
  (∀ l,l< childProjectionFrames σ m L.i L.c start ∨ childProjectionEnd σ m L.i L.c start≤ l →
      readBit z.mem base l=readBit a.mem base l) ∧
  z.input=a.input ∧ z.output=a.output ∧ z.coinPos=a.coinPos ∧
  (∀ l,60≤ l → l< base → (l< save ∨ save+48≤ l) → z.mem l=a.mem l)
end LongGroupTrace

end ExactPatternStream.ImplementationProof
end

/- Stage.LongGroupReturn -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof SoundProof CompletenessProof GroupReader
set_option maxRecDepth 10000
set_option maxHeartbeats 1300000
attribute [local irreducible] DynBrooks.run

def longGroupReturn (save entry : ℕ):=longGroupAbsorb save entry++
  longCloseCode save (entry+966)++longRearmCode save (entry+2059)

namespace LongGroupTrace
variable {w σ m n : ℕ} {L : Level} (g : LongGroupTrace w σ m n L)

def returned (base start save pc : ℕ) (parent : Label) (a z : Config w) : Prop :=
  z.pc=pc ∧ z.mem 37=packedLabelWord w σ m (L.i+1) parent ∧ z.mem 21=a.mem 21 ∧
  z.mem 22=1 ∧ z.mem 44=MachineProof.bitWord w (alphaOf parent) ∧
  (∃ work,HeaderImage z base start (g.image work 0)) ∧ ParkedChild z σ m L.i L.c base start g.row [] ∧
  (∀ l,l< start ∨ g.foot start+5≤ l → readBit z.mem base l=readBit a.mem base l) ∧
  z.input=a.input ∧ z.output=a.output ∧ z.coinPos=a.coinPos ∧
  (∀ l,60≤ l → l< base → (l< save ∨ save+48≤ l) → z.mem l=a.mem l)

noncomputable def returnCells (base start save : ℕ):=g.cells base start save∪g.closeCells base start save

def returns (Q : Program) (ω : ℕ→BitVec w) (base start save pc : ℕ) (parent : Label) (a : Config w) : Prop:=
  ∃ t,g.returned base start save pc parent a (run Q ω a t) ∧
    ∀ u≤ t,(run Q ω a u).written⊆a.written∪g.returnCells base start save
end LongGroupTrace

def LongReturnSpec {σ w : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length) (j : ℕ)
    (pre post : Program) (ω : ℕ→BitVec w) (base start save : ℕ) : Prop :=
    let L:=lvl (seededBuild P T seed) j
    let D:=lvl (seededBuild P T seed) (j+1)
    let g:=L.c+2
    let labelWidth:=levelBits σ P.length L.i
    let width:=slotBits (kCnt σ P.length) T.length
    let Q:=pre++longGroupReturn save pre.length++post
    let endPC:=pre.length+2320
    ∀ (S : List ParseTree) (A : List Bool) (parents : List ParseTree),
    (S=L.P ∧ A=L.AP ∧ parents=D.P) ∨ (S=L.T ∧ A=L.AT ∧ parents=D.T) →
    let Z:=payload S A L.i L.w L.u L.c L.v
    ∀ (idx p : ℕ) (emitted : idx< parents.length) (valid : p< Z.length) (group : LongGroupTrace w σ P.length T.length L),
    let parent:=(parents[idx]'emitted).label
    let ix:=p%g
    let x:=streamChildLabel Z p valid
    p/g=idx → ix+1=g → group.children=counterChildLabels L S A idx → group.values=payloadCounterInputs σ P.length L S A idx →
    group.seed=levelSeed seed L.i (g*labelWidth) →
    ChildProjectionFits w σ P.length L.i L.c base start → hashB σ P.length< g*labelWidth →
    childProjectionEnd σ P.length L.i L.c start≤ start+2*countHashBits σ P.length L.i L.c →
    width+3≤ w → 2*max 1 g<2^w → group.foot start<2^w → base+group.foot start/w+1<2^w →
    ∀ a : Config w,a.pc=pre.length → group.Ready base start ix a →
    a.mem 37=packedLabelWord w σ P.length L.i x → group.returns Q ω base start save endPC parent a

end ExactPatternStream.ImplementationProof
end

/- Stage.LongGroupMarkers -/
section
namespace ExactPatternStream.ImplementationProof
open CounterProof DynBrooks MachineProof SoundProof PackedRAM CompletenessProof HashProof GroupReader

set_option maxRecDepth 12000
set_option maxHeartbeats 900000

def longMarkerMemory {w σ m n : ℕ} {L : Level} (group : LongGroupTrace w σ m n L)
    (base start pos : ℕ) (mem : ℕ→BitVec w) := group.Ready base start (pos%(L.c+2)) ⟨0,mem,[],0,[],∅⟩

noncomputable def longMarkerArena {w σ m n : ℕ} {L : Level} (group : LongGroupTrace w σ m n L) (base start : ℕ) :=
  sweepMarkerCells∪group.cells base start 408

end ExactPatternStream.ImplementationProof
end

/- Stage.LongEvaluatorCode -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof

def sweepLongEvaluator (entry ret : ℕ) : Program:=
  sweepDispatchCode (entry+340) (entry+3256) (entry+1309)++
    longGroupAbsorb 408 (entry+340)++sweepShortPartialReturn ret++
    longGroupAbsorb 408 (entry+1309)++
    sweepMarkerPrefix (entry+2275) (longGroupAbsorb 408 (entry+2289))++
    longGroupReturn 408 (entry+3256)++sweepShortParentReturn ret

set_option maxRecDepth 20000

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassPhysicalRow -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof HashProof PackedRAM
set_option maxRecDepth 15000
set_option maxHeartbeats 2000000

def physicalShortRow (entry : ℕ) := sweepShortEvaluator entry (entry+2199)
def physicalLongRow (entry : ℕ) := sweepLongEvaluator entry (entry+5578)
def normalizedPhysicalCore (entry : ℕ) : Program :=
  patternNormalizedRow physicalShortRow physicalLongRow entry

def normalizedPhysicalRow (entry : ℕ) : Program :=
  normalizedPhysicalCore entry++textAccumulateCode (entry+8490)

end ExactPatternStream.ImplementationProof
end

/- Stage.CountedGroupRow -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

def countedGroupRow (body : ℕ→Program) (e : ℕ) : Program :=
  body e++textAccumulateCode (e+(body e).length)

end ExactPatternStream.MachineProof
end

/- Stage.TextPassPhysicalChild -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof SoundProof CompletenessProof OnlineReport GroupReader Dispatch

def countedOrdinal (L : Level) (S : List ParseTree) (A : List Bool) (k : ℕ) :=
  padRho (labels S) A L.u L.c L.v k

def countedCursor (L : Level) (S : List ParseTree) (A : List Bool) (k : ℕ) :=
  ((labels S).take k).foldl (padNext L.u L.v L.c) (triggerStart L.c (A.getD 0 false),padResidue L.c (-1))

def countedPending (L : Level) (S : List ParseTree) (A : List Bool) (k : ℕ) :=
  let pos:=countedOrdinal L S A k
  (counterChildLabels L S A (pos/L.g)).take (pos%L.g)

def ordinalPayload {σ m : ℕ} (seed : Seeds σ m) (w n base start : ℕ)
    (L : Level) (S : List ParseTree) (A : List Bool) (k : ℕ) :=
  let q:=countedCursor L S A k
  GroupPayloadMeaning seed w n base start L q.1 q.2 (countedPending L S A k)

noncomputable def ordinalLane {σ m : ℕ} (seed : Seeds σ m) (n : ℕ)
    (L : Level) (S : List ParseTree) (A : List Bool) (k : ℕ) :=
  let q:=countedCursor L S A k
  unfinishedLane seed n L q.1 q.2 (countedPending L S A k)

def ordinalPadding (L : Level) (S : List ParseTree) (A : List Bool) (k : ℕ) (x : Label) :=
  let q:=countedCursor L S A k
  if triggerHit L.u L.v L.c q.1 x then q.2.val else 0

def keptParent (L : Level) (S : List ParseTree) (A : List Bool) (parents : List ParseTree) (k : ℕ) (x : Label) :=
  let pos:=countedOrdinal L S A k
  if pos%L.g+1+ordinalPadding L S A k x=L.g then parents[pos/L.g]?.map ParseTree.label else none

def GroupChildKernelAt {σ m w : ℕ} (seed : Seeds σ m) (Q : Program) (ω : ℕ→BitVec w)
    (n base index start first last : ℕ) (L : Level) (S : List ParseTree) (A : List Bool)
    (parents : List ParseTree) (k : ℕ) (valid : k< S.length) (arena : Finset ℕ) : Prop :=
  let x:=S[k].label
  let c:=L.c
  let dt:=Nat.clog 2 (c+2)
  let bank:=start+2*countHashBits σ m index c+2*levelBits σ m index+(3*dt+1)
  let next:=keptParent L S A parents k x
  ∀ (a : Config w) (bytes : List Bool),a.pc=first → bytes.length=countPayloadBits σ m n index c →
    ordinalPayload seed w n base start L S A k bytes → HeaderImage a base start bytes →
    Coded σ m index x → TextParsedRow σ m index c base start (packedLabelWord w σ m index x) a.mem →
    PadParameters w (kCnt σ m) base bank (slotBits (kCnt σ m) n) dt a → (a.mem 33).toNat=c+2 →
    ∃ d, Reach Q ω a d ∧ d.pc=last ∧
      (∃ data, data.length=countPayloadBits σ m n index c ∧ ordinalPayload seed w n base start L S A (k+1) data ∧
        HeaderImage d base start data ∧ ∀ j,j< start ∨ start+data.length≤ j → readBit d.mem base j=readBit a.mem base j) ∧
      (d.mem 21).toNat=ordinalPadding L S A k x ∧ d.mem 22=MachineProof.bitWord w next.isSome ∧
      (∀ y,next=some y → d.mem 37=packedLabelWord w σ m (index+1) y ∧ d.mem 44=MachineProof.bitWord w (alphaOf y)) ∧
      (∀ j,230≤ j → j≠233 → j≠234 → j≤256 → d.mem j=a.mem j) ∧ TextPassFrame base arena a d

end ExactPatternStream.ImplementationProof
end

/- Stage.CountedPhysicalSites -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof SeedRow OnlineReport
set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

def physicalPatternSweep : Program :=patternSweepProgram 3312 normalizedPhysicalRow

def countedPhysicalProgram : Program :=countedPatternProgram physicalPatternSweep normalizedPhysicalRow

def physicalPatternEntry : ℕ:=patternScanEntry 3312+82

def physicalTextEntry : ℕ:=learnedReadAddress physicalPatternSweep+textLeafInputCode.length+25+82

structure PhysicalGroupCalls {σ w : ℕ} (P T : List (Fin σ)) (s : Seeds σ P.length) (ω : Tape w) : Prop where
  pattern : let B:=seededBuild P T s
    let base:=promotionHeapBase w σ P.length
    ∀ h,h≤ topIndex B → ∀ i,i< h →
      let L:=lvl B i
      let D:=lvl B (i+1)
      ∀ j (valid : j< L.P.length),GroupChildKernelAt s countedPhysicalProgram ω T.length base i
        (trainedPayloadStart σ P.length T.length B i) physicalPatternEntry (physicalPatternEntry+8490)
        L L.P L.AP D.P j valid (trainedParentArena w σ P.length T.length B h)
  text : let B:=seededBuild P T s
    let base:=promotionHeapBase w σ P.length
    ∀ i,i< topIndex B →
      let L:=lvl B i
      let D:=lvl B (i+1)
      ∀ j (valid : j< L.T.length),GroupChildKernelAt s countedPhysicalProgram ω T.length base i
        (trainedPayloadStart σ P.length T.length B i) physicalTextEntry (physicalTextEntry+8490)
        L L.T L.AT D.T j valid (trainedParentArena w σ P.length T.length B (topIndex B))

def CountedPhysicalGroups : Prop := ∀ k : ℕ,∃ W : ℕ,∀ cw,W≤ cw →
    ∀ {σ : ℕ} (P T : List (Fin σ)) (hm : 1≤ P.length),P.length≤ T.length → T.length≤2*P.length →
      3≤ T.length → σ≤ T.length^k → P≠List.replicate P.length (P[0]'hm) →
      ∀ (s : Seeds σ P.length) (ω : Tape (cw*ell T.length)),PhysicalGroupCalls P T s ω

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternGroupVisit -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof SoundProof CompletenessProof OnlineReport GroupReader Dispatch

set_option maxRecDepth 7000
set_option maxHeartbeats 1500000

def PatternGroupsAt {σ p w : ℕ} (P T : List (Fin σ)) (s : Seeds σ P.length) (a : ZMod p)
    (Q : Program) (ω : Tape w) (body : ℕ→Program) : Prop :=
  ∀ j (hj : j< P.length) (fs : PatternBank LaneMemory) (rows : List LearnedRow) (top : TopRegisters p),
    publicPatternState P T s a j=.reading fs rows top →
    ∀ ls stage rest x tot,TextVisit ((2^w-1)/2) fs (.raw P[j].val) ls (stage::rest) (some x) tot →
      let e:=patternScanEntry 3312+82
      let i:=ls.length
      let B:=seededBuild P T s
      let L:=lvl B i
      let z:=patternChildOrdinal P L fs i j
      ∀ hv : z< L.P.length,GroupChildKernelAt s Q ω T.length (promotionHeapBase w σ P.length) i
        (trainedPayloadStart σ P.length T.length B i) e (e+(body e).length) L L.P L.AP (lvl B (i+1)).P z hv
        (trainedParentArena w σ P.length T.length B top.index)

end ExactPatternStream.ImplementationProof
end

/- Stage.SweepPassShortReturn -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof SoundProof CompletenessProof GroupReader
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000
attribute [local irreducible] DynBrooks.run

namespace ShortGroupTrace
variable {w σ m n : ℕ} {L : Level} (g : ShortGroupTrace w σ m n L)

def closeCells (base start : ℕ) :=
  let bank:=g.bank start
  let root:=bank+Nat.clog 2 (L.c+2)*slotBits (kCnt σ m) n
  let h:=countHashBits σ m L.i L.c
  Finset.Ico 408 445∪(stackSpan w base bank root∪(putFieldCells base (g.foot start) w∪
    (putFieldCells base (start+h) w∪(putFieldCells base root w∪Finset.range 48))))

def returned (base start target : ℕ) (label : Label) (a b : Config w) :=
  b.pc=target ∧ b.mem 37=packedLabelWord w σ m (L.i+1) label ∧ b.mem 22=1 ∧ b.mem 44=MachineProof.bitWord w (alphaOf label) ∧
  HeaderImage b base start (g.image 0) ∧
  (∀ z,z< start ∨ g.foot start+5≤ z → readBit b.mem base z=readBit a.mem base z) ∧
  b.input=a.input ∧ b.output=a.output ∧ b.coinPos=a.coinPos ∧
  (∀ z,48≤ z → z< base → (z<408 ∨ 445≤ z) → b.mem z=a.mem z)

def returns (Q : Program) (ω : ℕ→BitVec w) (base start target : ℕ) (label : Label) (a : Config w) :=
  ∃ tm,g.returned base start target label a (run Q ω a tm) ∧
    ∀ t≤ tm,(run Q ω a t).written⊆a.written∪g.closeCells base start
end ShortGroupTrace

end ExactPatternStream.ImplementationProof
end

/- Stage.LongGroupDispatch -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof HashProof CounterProof SoundProof PackedRAM
set_option maxRecDepth 9000
set_option maxHeartbeats 900000

namespace LongGroupTrace
variable {w σ m n : ℕ} {L : Level} (g : LongGroupTrace w σ m n L)

def advance (x : Label) : LongGroupTrace w σ m n L:=
  let hit:=triggerHit L.u L.v L.c g.trigger x
  {g with trigger:=triggerRead L.u L.c g.trigger x,residue:=0,countdown:=(padEmit L.c (.marker L.i) x hit g.countdown).2}

def packet (x : Label):=fusedPacket L.c () (fun _ _=>()) id (.marker L.i) x (triggerHit L.u L.v L.c g.trigger x) g.countdown.val ()

def control (start : ℕ):=start+2*countHashBits σ m L.i L.c+2*levelBits σ m L.i

end LongGroupTrace

end ExactPatternStream.ImplementationProof
end

/- Stage.LongEvaluatorSites -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof
set_option maxRecDepth 18000

def LongSite (Q : Program) (entry : ℕ) (code : ℕ→Program) : Prop:=
  ∃ pre post : Program,pre.length=entry ∧ Q=pre++code pre.length++post

structure LongEvaluatorSites (Q : Program) (e ret : ℕ) : Prop where
  dispatch : LongSite Q e (fun pc=> sweepDispatchCode (pc+340) (pc+3256) (pc+1309))
  partialChild : LongSite Q (e+340) (longGroupAbsorb 408)
  partialReturn : LongSite Q (e+1306) (fun _=> sweepShortPartialReturn ret)
  paddedChild : LongSite Q (e+1309) (longGroupAbsorb 408)
  markers : LongSite Q (e+2275) (fun pc=> sweepMarkerPrefix pc (longGroupAbsorb 408 (pc+14)))
  lastChild : LongSite Q (e+3256) (longGroupReturn 408)
  parentReturn : LongSite Q (e+5576) (fun _=> sweepShortParentReturn ret)

end ExactPatternStream.ImplementationProof
end

/- Stage.LongEvaluatorFrame -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof

namespace LongGroupTrace
variable {w σ m n : ℕ} {L : Level} (g : LongGroupTrace w σ m n L)

def dispatchCells (w σ m : ℕ) (L : Level) (base start : ℕ) :=
  Finset.Ico 408 456∪((Finset.range 48∪putFieldCells base (control (σ:=σ) (m:=m) (L:=L) start) w)∪{150,152,154,155,156})

noncomputable def evaluatorCells (base start : ℕ) :=
  g.returnCells base start 408∪(sweepMarkerCells∪dispatchCells w σ m L base start)

structure Frame (base start : ℕ) (a b : Config w) : Prop where
  bits : ∀ z,z< start ∨ g.foot start+5≤ z → readBit b.mem base z=readBit a.mem base z
  high : ∀ z,160≤ z → z< base → (z<408 ∨ 456≤ z) → b.mem z=a.mem z
  input : b.input=a.input
  output : b.output=a.output
  coins : b.coinPos=a.coinPos
  writes : b.written⊆a.written∪g.evaluatorCells base start

end LongGroupTrace
end ExactPatternStream.ImplementationProof
end

/- Stage.CountedChildArena -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof SoundProof CompletenessProof OnlineReport

structure TrainedRowArea (w base limit : ℕ) (arena : Finset ℕ) : Prop where
  low : Finset.range 512⊆arena
  word : ∀ off≤ limit,putFieldCells base off w⊆arena
  stack : ∀ lo last,last≤ limit → stackSpan w base lo last⊆arena
  interval : ∀ lo hi,hi≤512 → Finset.Ico lo hi⊆arena

end ExactPatternStream.ImplementationProof
end

/- Stage.CountedChildBounds -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof SoundProof CompletenessProof OnlineReport

structure CountedChildBounds (w σ m n i base start : ℕ) (L : Level) (arena : Finset ℕ) : Prop where
  safe : 512≤ base
  wordPos : 0< w
  metadata : 3*Nat.clog 2 (L.c+2)+1≤ w
  slot : slotBits (kCnt σ m) n+3≤ w
  arity : 2*(L.c+2)<2^w
  endBit : start+countPayloadBits σ m n i L.c<2^w
  endAddr : base+(start+countPayloadBits σ m n i L.c)/w+1<2^w
  long : hashB σ m<(L.c+2)*levelBits σ m i →
    ChildProjectionFits w σ m i L.c base start ∧
    childProjectionEnd σ m i L.c start≤ start+2*countHashBits σ m i L.c ∧
    childProjectionCells w σ m i L.c base start⊆arena

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassNormalizedGate -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof HashProof CounterProof PackedRAM

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def normalizedGuardExit (entry : ℕ) (shortBody : ℕ→Program) (isShort : Prop) [Decidable isShort] (digit : ℕ) : ℕ :=
  if isShort then (if digit=0 then entry+53 else normalizedShortEntry entry)
  else if digit=0 then normalizedLongGate entry shortBody+45 else normalizedLongEntry entry shortBody

end ExactPatternStream.ImplementationProof
end

/- Stage.TextPassGroupImage -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof SoundProof CompletenessProof OnlineReport GroupReader

noncomputable def packedShortTrace {σ m w n : ℕ} (seed : Seeds σ m) (L : Level)
    (xs : List Label) (old : Fin (countHashBits σ m L.i L.c)→Bool)
    (q : TriggerState L.c) (r : Fin (L.c+2)) (done spare : Bool) : ShortGroupTrace w σ m n L :=
  ⟨xs,xs.map (cntOf σ m),counterRecordSeed (levelSeed seed L.i ((L.c+2)*levelBits σ m L.i)),
    old,q,0,r,done,spare⟩

noncomputable def packedLongTrace {σ m w n : ℕ} (seed : Seeds σ m) (L : Level)
    (xs : List Label) (q : TriggerState L.c) (r : Fin (L.c+2)) (done spare : Bool) : LongGroupTrace w σ m n L :=
  ⟨xs,xs.map (cntOf σ m),levelSeed seed L.i ((L.c+2)*levelBits σ m L.i),q,0,r,done,spare⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.TextPassGroupDecode -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof SoundProof CompletenessProof OnlineReport GroupReader
set_option maxHeartbeats 850000
set_option maxRecDepth 8000

noncomputable def groupRawFront {σ m : ℕ} (seed : Seeds σ m) (w : ℕ) (L : Level)
    (work : Fin (countHashBits σ m L.i L.c)→Bool) (q : TriggerState L.c) (r : Fin (L.c+2)) :=
  let count:=countHashBits σ m L.i L.c
  let width:=levelBits σ m L.i
  counterRecordPrefix count width L.c (counterRecordSeed (levelSeed seed L.i ((L.c+2)*width))) work
    (fun j=>(packedLabelWord w σ m L.i L.u).toNat.testBit j.val) (fun j=>(packedLabelWord w σ m L.i L.v).toNat.testBit j.val) q 0 r

noncomputable def groupRawImage {σ m : ℕ} (seed : Seeds σ m) (w n : ℕ) (L : Level) (xs : List Label)
    (work : Fin (countHashBits σ m L.i L.c)→Bool) (q : TriggerState L.c) (r : Fin (L.c+2))
    (root : ℕ) (done spare : Bool) :=
  groupRawFront seed w L work q r++(counterFields (slotBits (kCnt σ m) n) ((groupCounterState σ m n L.c xs).1++[root])++
    List.ofFn (counterAlphaFlags (xs.foldl (alphaRead L.i L.u L.v) none) done spare))

def groupBankOffset (σ m start : ℕ) (L : Level) :=
  start+2*countHashBits σ m L.i L.c+2*levelBits σ m L.i+(3*Nat.clog 2 (L.c+2)+1)

structure GroupDecoded {σ m w n base start : ℕ} (seed : Seeds σ m) (L : Level) (xs : List Label)
    (q : TriggerState L.c) (r : Fin (L.c+2)) (a : Config w) (bits : List Bool) where
  work : Fin (countHashBits σ m L.i L.c)→Bool
  root : ℕ
  done : Bool
  spare : Bool
  bytes : bits=groupRawImage seed w n L xs work q r root done spare
  image : HeaderImage a base start bits
  digit : SlotsAt a.mem base (groupBankOffset σ m start L+Nat.clog 2 (L.c+2)*slotBits (kCnt σ m) n) (slotBits (kCnt σ m) n) [root]
  fits : root<2^slotBits (kCnt σ m) n
  first : root=0 → xs=[]
  activeRoot : root≠0 → root=(groupCounterState σ m n L.c xs).2
  activeShort : (L.c+2)*levelBits σ m L.i≤ hashB σ m → root≠0 →
    ∃ old,work=shortBankImage old ((L.c+2)*levelBits σ m L.i) (BitVec.ofBoolListBE (keyOf σ m L.i xs)).toNat
  activeLong : hashB σ m<(L.c+2)*levelBits σ m L.i → root≠0 →
    ParkedWorkBits w σ m L.i L.c base start ((List.ofFn (levelSeed seed L.i ((L.c+2)*levelBits σ m L.i))).map
      (fun z=>(z.1.val,z.2.val))) xs work

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassOpenBounds -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof GroupReader

set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

def groupRootOffset (σ m n start : ℕ) (L : Level) :=
  groupBankOffset σ m start L+Nat.clog 2 (L.c+2)*slotBits (kCnt σ m) n

structure GroupOpenBounds (w σ m n base start : ℕ) (L : Level) (arena : Finset ℕ) : Prop where
  baseSafe : 512≤ base
  positive : 0< bigL σ m
  labelFit : levelBits σ m L.i<2^w
  keyFit : 2*((L.c+2)*levelBits σ m L.i+hashB σ m+4)<2^w
  hashFit : hashB σ m≤ w
  tailFit : slotBits (kCnt σ m) n+3≤ w
  high : groupRootOffset σ m n start L<2^w
  addr : base+groupRootOffset σ m n start L/w+1<2^w
  low : Finset.range 456⊆arena
  rootCells : putFieldCells base (groupRootOffset σ m n start L) w⊆arena
  keyCells : putFieldCells base (start+countHashBits σ m L.i L.c) w⊆arena
  longFit : hashB σ m<(L.c+2)*levelBits σ m L.i → ChildProjectionFits w σ m L.i L.c base start
  seedFit : hashB σ m<(L.c+2)*levelBits σ m L.i →
    hashQ (hashB σ m)*(2*childProjectionDepth σ m L.i L.c)≤ countHashBits σ m L.i L.c
  workFit : hashB σ m<(L.c+2)*levelBits σ m L.i →
    let dep:=childProjectionDepth σ m L.i L.c
    let q:=hashQ (hashB σ m)
    dep*(4*q+2)+4*q+(dep+1)*(4*q+2)≤ countHashBits σ m L.i L.c
  workCells : hashB σ m<(L.c+2)*levelBits σ m L.i → childProjectionCells w σ m L.i L.c base start⊆arena

structure GroupOpenFrame {w : ℕ} (base start length : ℕ) (arena : Finset ℕ) (a b : Config w) : Prop where
  input : b.input=a.input
  output : b.output=a.output
  coins : b.coinPos=a.coinPos
  space : b.written⊆a.written∪arena
  regs : ∀ j,j≠233 → (j<408 ∨ 456≤ j) → (j<48 ∨ 60≤ j) → j< base → b.mem j=a.mem j
  bits : ∀ j,j< start ∨ start+length≤ j → readBit b.mem base j=readBit a.mem base j

def GroupDecoded.at_gate {σ m w n base start : ℕ} {s : Seeds σ m} {L : Level}
    {xs : List Label} {q : TriggerState L.c} {r : Fin (L.c+2)} {bytes : List Bool} {a b : Config w}
    (d : GroupDecoded (n:=n) (base:=base) (start:=start) s L xs q r a bytes)
    (same : ∀ j,readBit b.mem base j=readBit a.mem base j) :
    GroupDecoded (n:=n) (base:=base) (start:=start) s L xs q r b bytes :=
  {d with image:=fun j hj=>(same _).trans (d.image j hj),digit:=slots_same [d.root] d.digit (fun j _=> same j)}

end ExactPatternStream.ImplementationProof
end

/- Stage.SweepPassShortSites -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof
def GroupSite (Q : Program) (pc : ℕ) (body : ℕ→Program) := ∃ pre post:Program,pre.length=pc ∧ Q=pre++body pre.length++post

end ExactPatternStream.ImplementationProof
end

/- Stage.SweepPassShortControl -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof CounterProof PackedRAM HashProof SoundProof
set_option maxRecDepth 13000
set_option maxHeartbeats 600000
attribute [local irreducible] DynBrooks.run

def laneControlCells (base start w σ m i c : ℕ) : Finset ℕ :=
  Finset.Ico 408 456∪((Finset.range 48∪putFieldCells base (start+2*countHashBits σ m i c+2*levelBits σ m i) w)∪{150,152,154,155,156})

structure GroupLaneEffect {w : ℕ} (base first stop : ℕ) (area : Finset ℕ) (a b : Config w) : Prop where
  bits : ∀ j,j< first ∨ stop≤ j → readBit b.mem base j=readBit a.mem base j
  registers : ∀ j,60≤ j → j< base → (j<150 ∨ 156< j) → (j<408 ∨ 456≤ j) → b.mem j=a.mem j
  input : b.input=a.input
  output : b.output=a.output
  coins : b.coinPos=a.coinPos
  writes : b.written⊆a.written∪area

namespace ShortGroupTrace
variable {w σ m n : ℕ} {L : Level} (g : ShortGroupTrace w σ m n L)
def packet (x : Label) := fusedPacket L.c () (fun _ _=>()) id (.marker L.i) x (triggerHit L.u L.v L.c g.trigger x) g.countdown.val ()
def after (x : Label) : ShortGroupTrace w σ m n L :=
  {g with
    trigger:=triggerRead L.u L.c g.trigger x
    residue:=0
    countdown:=(padEmit L.c (.marker L.i) x (triggerHit L.u L.v L.c g.trigger x) g.countdown).2}

end ShortGroupTrace

end ExactPatternStream.ImplementationProof
end

/- Stage.SweepPassShortPaths -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof CounterProof PackedRAM HashProof SoundProof CompletenessProof
set_option maxRecDepth 12000
set_option maxHeartbeats 900000
attribute [local irreducible] DynBrooks.run

namespace ShortGroupTrace
variable {w σ m n : ℕ} {L : Level} (g : ShortGroupTrace w σ m n L)
def response (Q : Program) (ω : ℕ→BitVec w) (base start slot ret amount : ℕ) (label : Option Label) (area : Finset ℕ) (a : Config w) :=
  ∃ d,Reach Q ω a d ∧ d.pc=ret ∧ HeaderImage d base start (g.image slot) ∧ d.mem 21=BitVec.ofNat w amount ∧
    d.mem 22=MachineProof.bitWord w label.isSome ∧
    (∀ y,label=some y → d.mem 37=packedLabelWord w σ m (L.i+1) y ∧ d.mem 44=MachineProof.bitWord w (alphaOf y)) ∧
    GroupLaneEffect base start (g.foot start+5) area a d
end ShortGroupTrace

end ExactPatternStream.ImplementationProof
end

/- Stage.LongEvaluatorBlocks -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof SoundProof CompletenessProof GroupReader
set_option maxRecDepth 10000
set_option maxHeartbeats 900000
attribute [local irreducible] DynBrooks.run

structure LongExecution {σ w : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (level base start : ℕ) (L : Level) (S : List ParseTree) (A : List Bool) (parents : List ParseTree)
    (idx : ℕ) (g : LongGroupTrace w σ P.length T.length L) : Prop where
  lengths : 1≤ P.length ∧ P.length≤ T.length ∧ T.length≤2*P.length ∧ 3≤ T.length
  word : ∃ exponent,σ≤ T.length^exponent ∧ 2*(64*(exponent+1)+33)*ell T.length≤ w
  live : level< topIndex (seededBuild P T seed)
  levelAt : L=lvl (seededBuild P T seed) level
  side : (S=L.P ∧ A=L.AP ∧ parents=(lvl (seededBuild P T seed) (level+1)).P) ∨
         (S=L.T ∧ A=L.AT ∧ parents=(lvl (seededBuild P T seed) (level+1)).T)
  children : g.children=counterChildLabels L S A idx
  values : g.values=payloadCounterInputs σ P.length L S A idx
  seedAt : g.seed=levelSeed seed L.i ((L.c+2)*levelBits σ P.length L.i)
  safe : 456≤ base
  fit : ChildProjectionFits w σ P.length L.i L.c base start
  mode : hashB σ P.length<(L.c+2)*levelBits σ P.length L.i
  geometry : childProjectionEnd σ P.length L.i L.c start≤ start+2*countHashBits σ P.length L.i L.c
  width : slotBits (kCnt σ P.length) T.length+3≤ w
  arity : 2*max 1 (L.c+2)<2^w
  cursor : g.foot start<2^w
  space : base+g.foot start/w+1<2^w

namespace LongExecution
variable {σ w level base start idx : ℕ} {P T : List (Fin σ)} {seed : Seeds σ P.length} {L : Level}
  {S : List ParseTree} {A : List Bool} {parents : List ParseTree} {g : LongGroupTrace w σ P.length T.length L}
  (env : LongExecution P T seed level base start L S A parents idx g)
include env

end LongExecution
end ExactPatternStream.ImplementationProof
end

/- Stage.LongEvaluatorDelivery -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof SoundProof

namespace LongGroupTrace
variable {w σ m n : ℕ} {L : Level} (g : LongGroupTrace w σ m n L)

def posted (base start next : ℕ) (parent : Option Label) (z : Config w):Prop:=
  (∃ work,HeaderImage z base start (g.image work next)) ∧
  ParkedChild z σ m L.i L.c base start g.row (g.children.take next) ∧
  z.mem 22=MachineProof.bitWord w parent.isSome ∧
  ∀ y,parent=some y → z.mem 37=packedLabelWord w σ m (L.i+1) y ∧ z.mem 44=MachineProof.bitWord w (alphaOf y)

end LongGroupTrace
end ExactPatternStream.ImplementationProof
end

/- Stage.PhysicalGroupFrames -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof SeedRow OnlineReport MeasureTheory MainProof
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

structure PhysicalGroupFrame {w : ℕ} (base start size : ℕ) (arena : Finset ℕ) (a b : Config w) : Prop where
  outside : ∀ t,t< start ∨ start+size≤ t → readBit b.mem base t=readBit a.mem base t
  constants : ∀ r,230≤ r → r≠233 → r≠234 → r≤256 → b.mem r=a.mem r
  frame : TextPassFrame base arena a b

end ExactPatternStream.ImplementationProof
end

/- Stage.PhysicalGroupReturn -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof SeedRow OnlineReport

def PlacedGroupReturn {σ m w : ℕ} (seed : Seeds σ m) (Q : Program) (ω : Tape w)
    (n base index start last : ℕ) (L : Level) (S : List ParseTree) (A : List Bool)
    (parents : List ParseTree) (k : ℕ) (valid : k< S.length) (arena : Finset ℕ) (a : Config w) : Prop :=
  let x:=S[k].label
  let next:=keptParent L S A parents k x
  let size:=countPayloadBits σ m n index L.c
  ∃ d,Reach Q ω a d ∧ d.pc=last ∧
    (∃ data,data.length=size ∧ ordinalPayload seed w n base start L S A (k+1) data ∧ HeaderImage d base start data) ∧
    (d.mem 21).toNat=ordinalPadding L S A k x ∧ d.mem 22=MachineProof.bitWord w next.isSome ∧
    (∀ y,next=some y → d.mem 37=packedLabelWord w σ m (index+1) y ∧ d.mem 44=MachineProof.bitWord w (alphaOf y)) ∧
    PhysicalGroupFrame base start size arena a d

end ExactPatternStream.ImplementationProof
end


