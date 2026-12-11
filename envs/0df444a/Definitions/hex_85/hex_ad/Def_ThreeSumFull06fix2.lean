-- Prove2me | Definitions.hex_85.hex_ad.Def_ThreeSumFull06fix2
-- name    : ThreeSumFull06fix2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T00:44:16.330452+00:00
-- url     : https://prove2.me/theorems/85ad6804-db2d-59a4-9760-c667e3a34283
-- title:
--   ThreeSumFull06fix2
-- statement:
--   ThreeSumFull06fix2 following staged handoff wave6/threesum/handoffs/threesum/06fix2/chunk_06fix2.lean. Three-sum full-closure chunk 06fix2 continuing the ThreeSumFull sequence; predecessor ThreeSumFull05fix is published (job 1b05ff02 PUBLISHED tid f67c7d64-7a52-5d2e-b6b4-9709bc8cfe2a). This is the cont-6 prelude-free restage of the burned 06fix: the lexical binder `prelude` (which the server rejects as kernel-primitive shadowing) is renamed to `hostProg` on 12 lines (ReportingHostRelocation unit, L1336-1368); body otherwise byte-identical to the failed 06fix. Sandbox-validated under Lean v4.33.1 (build_06fix2_cont6.log RESULT exit=0).
-- source:
--   Local v4.33.1 port; see wave6/threesum/handoffs/threesum/06fix2/chunk_06fix2.lean (gate run149).

import Definitions.hex_f6.hex_7c.Def_ThreeSumFull05fix
import Mathlib
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.SuccPred
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

section
/-! unit: Submission.ThreeSum.LightPrimeMinimum (from Submission/Submission/ThreeSum/LightPrimeMinimum.lean) -/

/-!
# Executing deterministic prime-score minimization

The same finite prime array supplies the candidate multipliers and the
auxiliary tests. The program streams exact scores at `q * primes i`, retaining
the first minimum. All weighted-score calls reuse one scratch region.
-/

namespace ThreeSum.LightPrimeMinimum

open Light WeightedScore

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

def candidateScore (primes : ℕ → ℕ) (s q nA nB nC : ℕ)
    (A B C : ℕ → ℤ) (i : ℕ) : ℤ :=
  (score primes s (q*primes i) nA nB nC A B C : ℤ)

def chosenIndex (primes : ℕ → ℕ) (s q nA nB nC : ℕ) (A B C : ℕ → ℤ) : ℕ :=
  LightMinimum.least (candidateScore primes s q nA nB nC A B C) s

def chosenPrime (primes : ℕ → ℕ) (s q nA nB nC : ℕ) (A B C : ℕ → ℤ) : ℕ :=
  primes (chosenIndex primes s q nA nB nC A B C)

theorem chosenIndex_lt (primes : ℕ → ℕ) {s q nA nB nC : ℕ}
    (A B C : ℕ → ℤ) (hs : 0 < s) :
    chosenIndex primes s q nA nB nC A B C < s :=
  LightMinimum.least_lt _ hs

theorem chosenPrime_min (primes : ℕ → ℕ) (s q nA nB nC : ℕ)
    (A B C : ℕ → ℤ) {i : ℕ} (hi : i < s) :
    score primes s (q*chosenPrime primes s q nA nB nC A B C) nA nB nC A B C ≤
      score primes s (q*primes i) nA nB nC A B C := by
  have h := LightMinimum.least_value_le
    (candidateScore primes s q nA nB nC A B C) s i hi
  dsimp only [candidateScore] at h
  exact_mod_cast h

theorem score_congr {primes : ℕ → ℕ} {s q nA nB nC : ℕ} {A A' B B' C C' : ℕ → ℤ}
    (ha : ∀ i < nA, A i = A' i) (hb : ∀ i < nB, B i = B' i)
    (hc : ∀ i < nC, C i = C' i) :
    score primes s q nA nB nC A B C = score primes s q nA nB nC A' B' C' := by
  unfold score Arithmetic.weightedFalseCount
  apply Finset.sum_congr rfl
  intro t ht
  simp only [ModuloCounts.triples, Finset.mem_product, Finset.mem_range] at ht
  simp only [ModuloCounts.difference, ha _ ht.1, hb _ ht.2.1, hc _ ht.2.2]
  rfl

theorem chosenPrime_congr {primes : ℕ → ℕ} {s q nA nB nC : ℕ}
    {A A' B B' C C' : ℕ → ℤ}
    (ha : ∀ i < nA, A i = A' i) (hb : ∀ i < nB, B i = B' i)
    (hc : ∀ i < nC, C i = C' i) :
    chosenPrime primes s q nA nB nC A B C = chosenPrime primes s q nA nB nC A' B' C' := by
  have hf : candidateScore primes s q nA nB nC A B C =
      candidateScore primes s q nA nB nC A' B' C' := by
    funext i
    unfold candidateScore
    rw [score_congr ha hb hc]
  simp only [chosenPrime,chosenIndex,hf]

/-- Arguments match the weighted-score procedure. Local 11 holds the best
score, 12 its index, 13 the scan counter, and 14 the newly computed score. -/
def body (pScore : ℕ) : Stmt :=
  (Stmt.seq (
  .call pScore [v 0,v 1,v 2,v 3,v 4,v 5,(Expr.op Op.mul (v 6 ) ( M (v 8))),v 7,v 8,v 9,v 10] 11 ) (Stmt.seq (
  .set 12 (k 0) ) (Stmt.seq (
  .for 13 (v 9) (
    (Stmt.seq (
    .call pScore [v 0,v 1,v 2,v 3,v 4,v 5,(Expr.op Op.mul (v 6 ) ( M ((Expr.op Op.add (v 8 ) ( v 13))))),v 7,v 8,v 9,v 10] 14 ) (
    .ite ((Cond.lt (v 14 ) ( v 11))) ((Stmt.seq (.set 11 (v 14) ) ( .set 12 (v 13)))) .skip))) ) (
  .set 0 (M ((Expr.op Op.add (v 8 ) ( v 12))))
))))

def time (maxMod nA nB nC s U : ℕ) : ℕ :=
  LightWeightedScore.runtimeTime maxMod nA nB nC s U +
    s*(LightWeightedScore.runtimeTime maxMod nA nB nC s U+100)+100

def Inv (μ : ℕ → ℤ) (f : ℕ → ℤ)
    (a b c nA nB nC q N aux s free : ℕ) (i : ℕ) (σ : State) : Prop :=
  ∃ (rval : ℤ) (ν : ℕ → ℤ),
    σ = ⟨frame [(a : ℤ),b,c,nA,nB,nC,q,N,aux,s,free,
      f (LightMinimum.least f i), LightMinimum.least f i,i,rval],ν⟩ ∧ Kept μ ν free

structure Procs (P : Program) (pMain : ℕ) where
  pScore : ℕ
  score : LightWeightedScore.Procs P pScore
  main : P[pMain]? = some (body pScore)

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The selected prime is computed from exact scores on the original input.
All semantic helper contracts follow from the concrete notation in `S.score`. -/
theorem Procs.meets {pMain : ℕ} (S : Procs P pMain)
    {μ : ℕ → ℤ} {a b c nA nB nC q N aux s free maxMod U : ℕ}
    (primes : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hq : 0 < q) (hs : 0 < s)
    (ha : a+nA ≤ free) (hb : b+nB ≤ free) (hc : c+nC ≤ free)
    (haux : aux+s ≤ free)
    (hnA : nA ≤ N) (hnB : nB ≤ N) (hnC : nC ≤ N)
    (hspace : LightWeightedScore.space free maxMod N U ≤ lim.space)
    (hword : (LightWeightedScore.word maxMod N s U : ℤ) ≤ lim.word)
    (hd : d+Nat.clog 2 maxMod+5 ≤ lim.depth)
    (hA : ∀ i < nA, |μ (a+i)| ≤ (U : ℤ))
    (hB : ∀ i < nB, |μ (b+i)| ≤ (U : ℤ))
    (hC : ∀ i < nC, |μ (c+i)| ≤ (U : ℤ))
    (hread : ∀ i < s, μ (aux+i) = (primes i : ℤ))
    (hprime : ∀ i < s, Nat.Prime (primes i))
    (hinj : ∀ i < s, ∀ j < s, primes i = primes j → i = j)
    (hproduct : ∀ i < s, ∀ j < s, q*primes i*primes j ≤ maxMod) :
    Meets lim P pMain d [a,b,c,nA,nB,nC,q,N,aux,s,free] μ
      (time maxMod nA nB nC s U)
      (fun r μ' => r = (chosenPrime primes s q nA nB nC
        (fun j => μ (a+j)) (fun j => μ (b+j)) (fun j => μ (c+j)) : ℤ) ∧
          Kept μ μ' free) := by
  let A := fun j => μ (a+j)
  let B := fun j => μ (b+j)
  let C := fun j => μ (c+j)
  let f := candidateScore primes s q nA nB nC A B C
  let ct := LightWeightedScore.runtimeTime maxMod nA nB nC s U
  have hfree : free ≤ lim.space := by
    have hh := (Nat.le_max_right _ _).trans hspace
    change free+(Nat.log 2 (maxMod+1)+2) ≤ lim.space at hh
    omega
  have hprodN : nA*nB*nC ≤ N^3 := by
    calc
      _ ≤ N*N*N := Nat.mul_le_mul (Nat.mul_le_mul hnA hnB) hnC
      _ = _ := by ring
  have hscoreWord : ((s*N^3 : ℕ) : ℤ) ≤ lim.word := by
    have hm : s*N^3 ≤ (s+1)*N^3 := Nat.mul_le_mul_right _ (by omega)
    have hh : s*N^3 ≤ LightWeightedScore.word maxMod N s U := by
      unfold LightWeightedScore.word
      omega
    exact (Int.ofNat_le.mpr hh).trans hword
  have hf (i : ℕ) : 0 ≤ f i ∧ f i ≤ lim.word := by
    unfold f candidateScore
    constructor
    · positivity
    · rw [score_eq_remaining primes s (q*primes i) nA nB nC A B C hprime hinj]
      exact (Int.ofNat_le.mpr ((remaining_le primes s (q*primes i) nA nB nC A B C s).trans
        (Nat.mul_le_mul_left s hprodN))).trans hscoreWord
  have hmaxWord : (maxMod : ℤ) ≤ lim.word := by
    have hh : maxMod ≤ LightWeightedScore.word maxMod N s U := by
      unfold LightWeightedScore.word
      omega
    exact (Int.ofNat_le.mpr hh).trans hword
  have hqimax (i : ℕ) (hi : i < s) : q*primes i ≤ maxMod :=
    (Nat.le_mul_of_pos_right _ (hprime 0 hs).pos).trans (hproduct i hi 0 hs)
  have hpiWord (i : ℕ) (hi : i < s) : (primes i : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr ((Nat.le_mul_of_pos_left (primes i) hq).trans (hqimax i hi))).trans
      hmaxWord
  have hqiWord (i : ℕ) (hi : i < s) : (q : ℤ)*(primes i : ℤ) ≤ lim.word := by
    have hh := (Int.ofNat_le.mpr (hqimax i hi)).trans hmaxWord
    exact_mod_cast hh
  have hcall (ν : ℕ → ℤ) (i : ℕ) (hi : i < s) (hkept : Kept μ ν free) :
      Meets lim P S.pScore (d+1)
        [a,b,c,nA,nB,nC,q*primes i,N,aux,s,free] ν ct
        (fun r ν' => r = f i ∧ Kept ν ν' free) := by
    have hAν : ∀ j < nA, |ν (a+j)| ≤ (U : ℤ) := by
      intro j hj
      rw [hkept _ (by omega)]
      exact hA j hj
    have hBν : ∀ j < nB, |ν (b+j)| ≤ (U : ℤ) := by
      intro j hj
      rw [hkept _ (by omega)]
      exact hB j hj
    have hCν : ∀ j < nC, |ν (c+j)| ≤ (U : ℤ) := by
      intro j hj
      rw [hkept _ (by omega)]
      exact hC j hj
    have hreadν : ∀ j < s, ν (aux+j) = (primes j : ℤ) := by
      intro j hj
      exact (hkept _ (by omega)).trans (hread j hj)
    apply (S.score.meets (d := d+1) primes hw (Nat.mul_pos hq (hprime i hi).pos)
      (hqimax i hi) ha hb hc haux hnA hnB hnC hspace hword (by omega)
      hAν hBν hCν hreadν hprime hinj (hproduct i hi)).mono le_rfl
    intro r ν' ⟨hr,hkeep⟩
    refine ⟨hr.trans ?_,hkeep⟩
    unfold f candidateScore
    congr 1
    exact score_congr (fun j hj => hkept _ (by omega))
      (fun j hj => hkept _ (by omega)) (fun j hj => hkept _ (by omega))
  have hp0 := hpiWord 0 hs
  have hq0 := hqiWord 0 hs
  have hq0nonneg : (0 : ℤ) ≤ (q : ℤ)*(primes 0 : ℤ) := by positivity
  have hread0 : μ aux = (primes 0 : ℤ) := by simpa using hread 0 hs
  apply Meets.of_body S.main
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((hcall μ 0 hs (fun _ _ => rfl)) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (hcall μ 0 hs (fun _ _ => rfl)) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hread0, ct, ]; first | omega | (ring_nf; omega)) | omega | (simp [hread0, ct] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hread0, ct] <;> omega)
      on_goal -1 => (rintro result μ₀ ⟨hresult,hkept₀⟩; try with_unfolding_none refine Ends.skip ?_))
  subst result
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen 0 ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine Ends.pieceThen (Ends.for (T := s*(ct+100)+20)
    (Q := Inv μ f a b c nA nB nC q N aux s free s)
    (Inv μ f a b c nA nB nC q N aux s free) s (ct+80)
    ?_ ?_ ?_ ?_ (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ct, ]; first | omega | (ring_nf; omega)) | omega | (simp [ct] <;> first | omega | (ring_nf; omega))))) ?_ (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ct, ]; first | omega | (ring_nf; omega)) | omega | (simp [ct] <;> first | omega | (ring_nf; omega))))
  · refine ⟨0,μ₀,?_,hkept₀⟩
    simp only [LightMinimum.least,update_frame_setLocal]
    exact congrArg (fun loc => (⟨loc,μ₀⟩ : State)) (frame_append_zeros _ 1).symm
  · rintro i _ hi _ ⟨rval,ν,rfl,hkept⟩
    have hbest : LightMinimum.least f i < s := LightMinimum.least_lt_of_le f hs (by omega)
    have hpi := hpiWord i hi
    have hqi := hqiWord i hi
    have hqinonneg : (0 : ℤ) ≤ (q : ℤ)*(primes i : ℤ) := by positivity
    have hreadν : ν (aux+i) = (primes i : ℤ) := (hkept _ (by omega)).trans (hread i hi)
    have hfi := hf i
    have hfb := hf (LightMinimum.least f i)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((hcall ν i hi hkept) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (hcall ν i hi hkept) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hreadν, ct, ]; first | omega | (ring_nf; omega)) | omega | (simp [hreadν, ct] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hreadν, ct] <;> omega)
      on_goal -1 => (rintro result ν₁ ⟨hresult,hkeep₁⟩; try with_unfolding_none refine Ends.skip ?_))
    subst result
    have hkept₁ : Kept μ ν₁ free := fun j hj => (hkeep₁ j hj).trans (hkept j hj)
    refine Ends.iteLast (fun hcmp => ?_) (fun hcmp => ?_) (by ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega))
    · have hcmp' : f i < f (LightMinimum.least f i) := by simpa using hcmp
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (f i) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen i ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      refine ⟨by simp,f i,ν₁,?_,hkept₁⟩
      simp [LightMinimum.least,hcmp',update_frame_setLocal]
    · have hcmp' : ¬ f i < f (LightMinimum.least f i) := by simpa using hcmp
      apply Ends.skip
      refine ⟨by simp,f i,ν₁,?_,hkept₁⟩
      simp [LightMinimum.least,hcmp',update_frame_setLocal]
  · intro σ _ hI
    exact hI
  · rintro i _ hi _ ⟨rval,ν,rfl,hkept⟩
    simp
  · rintro σ ⟨rval,ν,rfl,hkept⟩
    have hbest : LightMinimum.least f s < s := LightMinimum.least_lt f hs
    have hbestWord := hpiWord (LightMinimum.least f s) hbest
    have hreadBest : ν (aux+LightMinimum.least f s) =
        (primes (LightMinimum.least f s) : ℤ) :=
      (hkept _ (by omega)).trans (hread _ hbest)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (primes (LightMinimum.least f s)) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hreadBest, ct, ]; first | omega | (ring_nf; omega)) | omega | (simp [hreadBest, ct] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hreadBest, ct] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨by simp [chosenPrime,chosenIndex,f,A,B,C],hkept⟩

def program : Program :=
  [body 1, LightWeightedScore.body 3 2, LightWeightedScore.jointBody 7,
    LightModuloCounts.body 4 5 9 6 14, LightCapacity.body,
    LightResidueHistogram.body 6 8, LightResidues.residuesBody 7, emodBody,
    LightHistogram.histogramBody 13, LightCyclic.body 10 12,
    LightKaratsuba.body 10 11 12 13, halfBody, LightArray.linearBody, fillBody,
    LightLookupSum.body]

def program_count_procs : LightModuloCounts.Procs program 3 where
  pCapacity := 4
  pHist := 5
  pCyclic := 9
  pResidues := 6
  pEmod := 7
  pHistogram := 8
  pMultiply := 10
  pHalf := 11
  pLinear := 12
  pFill := 13
  pLookup := 14
  main := rfl
  capacity := rfl
  hist := rfl
  residues := rfl
  emod := rfl
  histogram := rfl
  cyclic := rfl
  multiply := ⟨rfl,rfl,rfl,rfl⟩
  lookup := rfl

def program_score_procs : LightWeightedScore.Procs program 1 where
  pCount := 3
  pJoint := 2
  count := program_count_procs
  main := rfl
  joint := rfl

def program_procs : Procs program 0 where
  pScore := 1
  score := program_score_procs
  main := rfl

theorem program_meets
    {μ : ℕ → ℤ} {a b c nA nB nC q N aux s free maxMod U : ℕ}
    (primes : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hq : 0 < q) (hs : 0 < s)
    (ha : a+nA ≤ free) (hb : b+nB ≤ free) (hc : c+nC ≤ free)
    (haux : aux+s ≤ free)
    (hnA : nA ≤ N) (hnB : nB ≤ N) (hnC : nC ≤ N)
    (hspace : LightWeightedScore.space free maxMod N U ≤ lim.space)
    (hword : (LightWeightedScore.word maxMod N s U : ℤ) ≤ lim.word)
    (hd : d+Nat.clog 2 maxMod+5 ≤ lim.depth)
    (hA : ∀ i < nA, |μ (a+i)| ≤ (U : ℤ))
    (hB : ∀ i < nB, |μ (b+i)| ≤ (U : ℤ))
    (hC : ∀ i < nC, |μ (c+i)| ≤ (U : ℤ))
    (hread : ∀ i < s, μ (aux+i) = (primes i : ℤ))
    (hprime : ∀ i < s, Nat.Prime (primes i))
    (hinj : ∀ i < s, ∀ j < s, primes i = primes j → i = j)
    (hproduct : ∀ i < s, ∀ j < s, q*primes i*primes j ≤ maxMod) :
    Meets lim program 0 d [a,b,c,nA,nB,nC,q,N,aux,s,free] μ
      (time maxMod nA nB nC s U)
      (fun r μ' => r = (chosenPrime primes s q nA nB nC
        (fun j => μ (a+j)) (fun j => μ (b+j)) (fun j => μ (c+j)) : ℤ) ∧
          Kept μ μ' free) :=
  program_procs.meets primes hw hq hs ha hb hc haux hnA hnB hnC hspace hword hd
    hA hB hC hread hprime hinj hproduct

end ThreeSum.LightPrimeMinimum
end

section
/-! unit: Submission.ThreeSum.LightPrimeChain (from Submission/Submission/ThreeSum/LightPrimeChain.lean) -/

/-!
# Executing a deterministic chain of contracting moduli

Each level runs the concrete prime-score minimum program and multiplies the
current modulus by its returned prime. The exact finite contraction theorem
applies to this executed choice, with all original triple multiplicities.
-/

namespace ThreeSum.LightPrimeChain

open Light WeightedScore LightPrimeMinimum Finset
open scoped BigOperators

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

def modulus (primes : ℕ → ℕ) (s nA nB nC : ℕ) (A B C : ℕ → ℤ) : ℕ → ℕ
  | 0 => 1
  | r+1 =>
    let q := modulus primes s nA nB nC A B C r
    q * chosenPrime primes s q nA nB nC A B C

theorem modulus_congr {primes : ℕ → ℕ} {s nA nB nC : ℕ}
    {A A' B B' C C' : ℕ → ℤ}
    (ha : ∀ i < nA, A i = A' i) (hb : ∀ i < nB, B i = B' i)
    (hc : ∀ i < nC, C i = C' i) (r : ℕ) :
    modulus primes s nA nB nC A B C r = modulus primes s nA nB nC A' B' C' r := by
  induction r with
  | zero => rfl
  | succ r ih =>
      simp only [modulus,ih]
      rw [chosenPrime_congr ha hb hc]

theorem modulus_pos (primes : ℕ → ℕ) {s nA nB nC : ℕ}
    (A B C : ℕ → ℤ) (hs : 0 < s)
    (hprime : ∀ i < s, Nat.Prime (primes i)) (r : ℕ) :
    0 < modulus primes s nA nB nC A B C r := by
  induction r with
  | zero => simp [modulus]
  | succ r ih =>
      exact Nat.mul_pos ih
        (hprime _ (chosenIndex_lt primes A B C hs)).pos

theorem modulus_bounds (primes : ℕ → ℕ) {s nA nB nC : ℕ}
    (A B C : ℕ → ℤ) (hs : 0 < s) (y Y r : ℕ)
    (hlo : ∀ i < s, y ≤ primes i) (hhi : ∀ i < s, primes i ≤ Y) :
    y^r ≤ modulus primes s nA nB nC A B C r ∧
      modulus primes s nA nB nC A B C r ≤ Y^r := by
  induction r with
  | zero => simp [modulus]
  | succ r ih =>
      have hidx := chosenIndex_lt (q := modulus primes s nA nB nC A B C r)
        (nA := nA) (nB := nB) (nC := nC) primes A B C hs
      constructor
      · simpa only [modulus,pow_succ,chosenPrime] using Nat.mul_le_mul ih.1 (hlo _ hidx)
      · simpa only [modulus,pow_succ,chosenPrime] using Nat.mul_le_mul ih.2 (hhi _ hidx)

/-- Convert the finite-prime averaging theorem to the actual array order. -/
theorem sum_scores_le_log (primes : ℕ → ℕ) (s q nA nB nC : ℕ)
    (A B C : ℕ → ℤ) (y M : ℕ) (hy : 1 < y)
    (hprime : ∀ i < s, Nat.Prime (primes i))
    (hinj : ∀ i < s, ∀ j < s, primes i = primes j → i = j)
    (hlo : ∀ i < s, y ≤ primes i)
    (hbound : ∀ t ∈ ModuloCounts.triples nA nB nC,
      (ModuloCounts.difference A B C t).natAbs ≤ M) :
    (∑ i ∈ range s, score primes s (q*primes i) nA nB nC A B C) ≤
      Nat.log y M * score primes s q nA nB nC A B C := by
  let pool := auxiliarySet primes s
  have hpr : ∀ p ∈ pool, Nat.Prime p := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact hprime i (mem_range.mp hi)
  have hlow : ∀ p ∈ pool, y ≤ p := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact hlo i (mem_range.mp hi)
  have hsum : (∑ i ∈ range s, score primes s (q*primes i) nA nB nC A B C) =
      ∑ p ∈ pool, score primes s (q*p) nA nB nC A B C := by
    symm
    unfold pool auxiliarySet
    rw [sum_image]
    intro i hi j hj heq
    exact hinj i (mem_range.mp hi) j (mem_range.mp hj) heq
  rw [hsum]
  have havg := PrimeChain.sum_scores_le_log (ModuloCounts.triples nA nB nC)
    (ModuloCounts.difference A B C) (Arithmetic.missWeight (Auxiliary.moduli pool))
    (Arithmetic.missWeight_zero _) pool q y M hy hpr hlow hbound
  simpa only [PrimeChain.score_eq_weightedFalseCount,score,pool] using havg

theorem chosenPrime_contracts (primes : ℕ → ℕ) (s q nA nB nC : ℕ)
    (A B C : ℕ → ℤ) (y M : ℕ) (hy : 1 < y)
    (hprime : ∀ i < s, Nat.Prime (primes i))
    (hinj : ∀ i < s, ∀ j < s, primes i = primes j → i = j)
    (hlo : ∀ i < s, y ≤ primes i)
    (hbound : ∀ t ∈ ModuloCounts.triples nA nB nC,
      (ModuloCounts.difference A B C t).natAbs ≤ M) :
    s * score primes s (q*chosenPrime primes s q nA nB nC A B C) nA nB nC A B C ≤
      Nat.log y M * score primes s q nA nB nC A B C := by
  calc
    _ = ∑ _i ∈ range s,
        score primes s (q*chosenPrime primes s q nA nB nC A B C) nA nB nC A B C := by simp
    _ ≤ ∑ i ∈ range s, score primes s (q*primes i) nA nB nC A B C := by
      exact sum_le_sum fun i hi => chosenPrime_min primes s q nA nB nC A B C (mem_range.mp hi)
    _ ≤ _ := sum_scores_le_log primes s q nA nB nC A B C y M hy hprime hinj hlo hbound

/-- Exact contraction for the same minimum choices returned by the program. -/
theorem modulus_score_bound (primes : ℕ → ℕ) (s nA nB nC : ℕ)
    (A B C : ℕ → ℤ) (y M r : ℕ) (hy : 1 < y)
    (hprime : ∀ i < s, Nat.Prime (primes i))
    (hinj : ∀ i < s, ∀ j < s, primes i = primes j → i = j)
    (hlo : ∀ i < s, y ≤ primes i)
    (hbound : ∀ t ∈ ModuloCounts.triples nA nB nC,
      (ModuloCounts.difference A B C t).natAbs ≤ M) :
    s^r * score primes s (modulus primes s nA nB nC A B C r) nA nB nC A B C ≤
      (Nat.log y M)^r * score primes s 1 nA nB nC A B C := by
  induction r with
  | zero => simp [modulus]
  | succ r ih =>
      let q := modulus primes s nA nB nC A B C r
      have hstep := chosenPrime_contracts primes s q nA nB nC A B C y M
        hy hprime hinj hlo hbound
      calc
        _ = s^r * (s * score primes s
            (q*chosenPrime primes s q nA nB nC A B C) nA nB nC A B C) := by
          simp only [modulus,q,pow_succ]
          ring
        _ ≤ s^r * (Nat.log y M * score primes s q nA nB nC A B C) :=
          Nat.mul_le_mul_left _ hstep
        _ = Nat.log y M * (s^r * score primes s q nA nB nC A B C) := by ring
        _ ≤ Nat.log y M * ((Nat.log y M)^r * score primes s 1 nA nB nC A B C) :=
          Nat.mul_le_mul_left _ ih
        _ = _ := by ring

theorem difference_bound {nA nB nC U : ℕ} {A B C : ℕ → ℤ}
    (hA : ∀ i < nA, |A i| ≤ (U : ℤ))
    (hB : ∀ i < nB, |B i| ≤ (U : ℤ))
    (hC : ∀ i < nC, |C i| ≤ (U : ℤ)) :
    ∀ t ∈ ModuloCounts.triples nA nB nC,
      (ModuloCounts.difference A B C t).natAbs ≤ 3*U := by
  intro t ht
  simp only [ModuloCounts.triples,mem_product,mem_range] at ht
  have ha := abs_le.mp (hA _ ht.1)
  have hb := abs_le.mp (hB _ ht.2.1)
  have hc := abs_le.mp (hC _ ht.2.2)
  have hh : |ModuloCounts.difference A B C t| ≤ (3*U : ℤ) := by
    unfold ModuloCounts.difference
    exact abs_le.mpr ⟨by omega,by omega⟩
  rw [← Int.natCast_natAbs] at hh
  exact_mod_cast hh

/-- Arguments: A, B, C, their lengths, maximum length, prime array, its length,
number of levels, and the first free address. The prefix moduli occupy the
next `levels+1` cells. Every helper reuses the region beyond those cells. -/
def body (pMinimum : ℕ) : Stmt :=
  (Stmt.seq (
  .set 11 (k 1) ) (Stmt.seq (
  .set 14 ((Expr.op Op.add (Expr.op Op.add (v 10 ) ( v 9 )) ( k 1))) ) (Stmt.seq (
  .store (v 10) (v 11) ) (Stmt.seq (
  .for 12 (v 9) (
    (Stmt.seq (
    .call pMinimum [v 0,v 1,v 2,v 3,v 4,v 5,v 11,v 6,v 7,v 8,v 14] 13 ) (Stmt.seq (
    .set 11 ((Expr.op Op.mul (v 11 ) ( v 13))) ) (
    .store ((Expr.op Op.add (Expr.op Op.add (v 10 ) ( v 12 )) ( k 1))) (v 11))))) ) (
  .set 0 (v 11)
)))))

def time (maxMod nA nB nC s U levels : ℕ) : ℕ :=
  levels*(LightPrimeMinimum.time maxMod nA nB nC s U+100)+100

def space (free maxMod N U levels : ℕ) : ℕ :=
  LightWeightedScore.space (free+levels+1) maxMod N U

def Inv (μ : ℕ → ℤ) (qs : ℕ → ℕ)
    (a b c nA nB nC N aux s levels free : ℕ) (i : ℕ) (σ : State) : Prop :=
  ∃ (pval : ℤ) (ν : ℕ → ℤ),
    σ = ⟨frame [(a : ℤ),b,c,nA,nB,nC,N,aux,s,levels,free,
      qs i,i,pval,free+levels+1],ν⟩ ∧
      (∀ j ≤ i, ν (free+j) = (qs j : ℤ)) ∧ Kept μ ν free

structure Procs (P : Program) (pMain : ℕ) where
  pMinimum : ℕ
  minimum : LightPrimeMinimum.Procs P pMinimum
  main : P[pMain]? = some (body pMinimum)

variable {lim : Limits} {P : Program} {d : ℕ}

/-- Execute every level of the deterministic modulus chain, retaining every
prefix modulus and preserving all original cells below `free`. -/
theorem Procs.meets {pMain : ℕ} (S : Procs P pMain)
    {μ : ℕ → ℤ} {a b c nA nB nC N aux s levels free maxMod U Y : ℕ}
    (primes : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hs : 0 < s)
    (ha : a+nA ≤ free) (hb : b+nB ≤ free) (hc : c+nC ≤ free)
    (haux : aux+s ≤ free)
    (hnA : nA ≤ N) (hnB : nB ≤ N) (hnC : nC ≤ N)
    (hspace : space free maxMod N U levels ≤ lim.space)
    (hword : (LightWeightedScore.word maxMod N s U : ℤ) ≤ lim.word)
    (hd : d+Nat.clog 2 maxMod+6 ≤ lim.depth)
    (hA : ∀ i < nA, |μ (a+i)| ≤ (U : ℤ))
    (hB : ∀ i < nB, |μ (b+i)| ≤ (U : ℤ))
    (hC : ∀ i < nC, |μ (c+i)| ≤ (U : ℤ))
    (hread : ∀ i < s, μ (aux+i) = (primes i : ℤ))
    (hprime : ∀ i < s, Nat.Prime (primes i))
    (hinj : ∀ i < s, ∀ j < s, primes i = primes j → i = j)
    (hhi : ∀ i < s, primes i ≤ Y)
    (hmax : Y^(levels+1) ≤ maxMod) :
    Meets lim P pMain d [a,b,c,nA,nB,nC,N,aux,s,levels,free] μ
      (time maxMod nA nB nC s U levels)
      (fun r μ' =>
        r = (modulus primes s nA nB nC
          (fun j => μ (a+j)) (fun j => μ (b+j)) (fun j => μ (c+j)) levels : ℤ) ∧
        (∀ i ≤ levels, μ' (free+i) = (modulus primes s nA nB nC
          (fun j => μ (a+j)) (fun j => μ (b+j)) (fun j => μ (c+j)) i : ℤ)) ∧
        Kept μ μ' free) := by
  let A := fun j => μ (a+j)
  let B := fun j => μ (b+j)
  let C := fun j => μ (c+j)
  let qs := modulus primes s nA nB nC A B C
  let ct := LightPrimeMinimum.time maxMod nA nB nC s U
  have hwork : free+levels+1 ≤ lim.space := by
    have hh := (Nat.le_max_right _ _).trans hspace
    change free+levels+1+(Nat.log 2 (maxMod+1)+2) ≤ lim.space at hh
    omega
  have hY : 1 ≤ Y := (hprime 0 hs).one_lt.le.trans (hhi 0 hs)
  have hqpos (i : ℕ) : 0 < qs i := modulus_pos primes A B C hs hprime i
  have hqhi (i : ℕ) : qs i ≤ Y^i :=
    (modulus_bounds primes A B C hs 0 Y i (fun _ _ => Nat.zero_le _) hhi).2
  have hmaxWord : (maxMod : ℤ) ≤ lim.word := by
    have hh : maxMod ≤ LightWeightedScore.word maxMod N s U := by
      unfold LightWeightedScore.word
      omega
    exact (Int.ofNat_le.mpr hh).trans hword
  have hqWord (i : ℕ) (hi : i ≤ levels) : (qs i : ℤ) ≤ lim.word := by
    have hh : qs i ≤ maxMod := (hqhi i).trans
      ((Nat.pow_le_pow_right hY (by omega : i ≤ levels+1)).trans hmax)
    exact (Int.ofNat_le.mpr hh).trans hmaxWord
  have hproducts (i : ℕ) (hi : i < levels) :
      ∀ j < s, ∀ k < s, qs i*primes j*primes k ≤ maxMod := by
    intro j hj k hk
    calc
      _ ≤ Y^i*Y*Y := Nat.mul_le_mul (Nat.mul_le_mul (hqhi i) (hhi j hj)) (hhi k hk)
      _ = Y^(i+2) := by simp [pow_succ]
      _ ≤ Y^(levels+1) := Nat.pow_le_pow_right hY (by omega)
      _ ≤ maxMod := hmax
  apply Meets.of_body S.main
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen 1 ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (free+levels+1) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen free (1 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine Ends.pieceThen (Ends.for (T := levels*(ct+100)+20)
    (Q := Inv μ qs a b c nA nB nC N aux s levels free levels)
    (Inv μ qs a b c nA nB nC N aux s levels free) levels (ct+80)
    ?_ ?_ ?_ ?_ (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ct, ]; first | omega | (ring_nf; omega)) | omega | (simp [ct] <;> first | omega | (ring_nf; omega))))) ?_ (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ct, ]; first | omega | (ring_nf; omega)) | omega | (simp [ct] <;> first | omega | (ring_nf; omega))))
  · refine ⟨0,Function.update μ free (1 : ℤ),?_,?_,?_⟩
    · simp [qs,modulus,update_frame_setLocal]
    · intro j hj
      have hj0 : j = 0 := by omega
      simp [hj0,qs,modulus]
    · intro j hj
      exact Function.update_of_ne (by omega) _ _
  · rintro i _ hi _ ⟨pval,ν,rfl,hwritten,hkept⟩
    have hAν : ∀ j < nA, |ν (a+j)| ≤ (U : ℤ) := by
      intro j hj
      rw [hkept _ (by omega)]
      exact hA j hj
    have hBν : ∀ j < nB, |ν (b+j)| ≤ (U : ℤ) := by
      intro j hj
      rw [hkept _ (by omega)]
      exact hB j hj
    have hCν : ∀ j < nC, |ν (c+j)| ≤ (U : ℤ) := by
      intro j hj
      rw [hkept _ (by omega)]
      exact hC j hj
    have hreadν : ∀ j < s, ν (aux+j) = (primes j : ℤ) := by
      intro j hj
      exact (hkept _ (by omega)).trans (hread j hj)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((S.minimum.meets (d := d+1) (q := qs i) (free := free+levels+1) primes hw (hqpos i) hs (by omega) (by omega) (by omega) (by omega) hnA hnB hnC hspace hword (by omega) hAν hBν hCν hreadν hprime hinj (hproducts i hi)) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (S.minimum.meets (d := d+1) (q := qs i) (free := free+levels+1) primes hw (hqpos i) hs (by omega) (by omega) (by omega) (by omega) hnA hnB hnC hspace hword (by omega) hAν hBν hCν hreadν hprime hinj (hproducts i hi)) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ct, ]; first | omega | (ring_nf; omega)) | omega | (simp [ct] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, ct] <;> omega)
      on_goal -1 => (rintro result ν₁ ⟨hresult,hkeep₁⟩; try with_unfolding_none refine Ends.skip ?_))
    have hchosen : chosenPrime primes s (qs i) nA nB nC
        (fun j => ν (a+j)) (fun j => ν (b+j)) (fun j => ν (c+j)) =
        chosenPrime primes s (qs i) nA nB nC A B C :=
      chosenPrime_congr (fun j hj => hkept _ (by omega))
        (fun j hj => hkept _ (by omega)) (fun j hj => hkept _ (by omega))
    rw [hchosen] at hresult
    subst result
    have hnext := hqWord (i+1) (by omega)
    have hprodWord : (qs i : ℤ)*(chosenPrime primes s (qs i) nA nB nC A B C : ℤ) ≤
        lim.word := by simpa only [qs,modulus,Nat.cast_mul] using hnext
    have hprodNonneg : (0 : ℤ) ≤
        (qs i : ℤ)*(chosenPrime primes s (qs i) nA nB nC A B C : ℤ) := by positivity
    dsimp only [qs] at hprodWord hprodNonneg
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (qs (i+1)) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, qs, modulus, ct, ]; first | omega | (ring_nf; omega)) | omega | (simp [qs, modulus, ct] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, qs, modulus, ct] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (free+i+1) (qs (i+1)) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ct, ]; first | omega | (ring_nf; omega)) | omega | (simp [ct] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, ct] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨by simp,chosenPrime primes s (qs i) nA nB nC A B C,
      Function.update ν₁ (free+i+1) (qs (i+1) : ℤ),?_,?_,?_⟩
    · simp [update_frame_setLocal]
    · intro j hj
      by_cases heq : j = i+1
      · simp [heq,Nat.add_assoc]
      · rw [Function.update_of_ne (by omega)]
        exact (hkeep₁ _ (by omega)).trans (hwritten j (by omega))
    · intro j hj
      rw [Function.update_of_ne (by omega)]
      exact (hkeep₁ _ (by omega)).trans (hkept j hj)
  · intro σ _ hI
    exact hI
  · rintro i _ hi _ ⟨pval,ν,rfl,hwritten,hkept⟩
    simp
  · rintro σ ⟨pval,ν,rfl,hwritten,hkept⟩
    have hfinal := hqWord levels le_rfl
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (qs levels) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ct, ]; first | omega | (ring_nf; omega)) | omega | (simp [ct] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, ct] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨by simp [qs,A,B,C],hwritten,hkept⟩

def program : Program :=
  [body 1, LightPrimeMinimum.body 2, LightWeightedScore.body 4 3,
    LightWeightedScore.jointBody 8, LightModuloCounts.body 5 6 10 7 15,
    LightCapacity.body, LightResidueHistogram.body 7 9, LightResidues.residuesBody 8,
    emodBody, LightHistogram.histogramBody 14, LightCyclic.body 11 13,
    LightKaratsuba.body 11 12 13 14, halfBody, LightArray.linearBody, fillBody,
    LightLookupSum.body]

def program_count_procs : LightModuloCounts.Procs program 4 where
  pCapacity := 5
  pHist := 6
  pCyclic := 10
  pResidues := 7
  pEmod := 8
  pHistogram := 9
  pMultiply := 11
  pHalf := 12
  pLinear := 13
  pFill := 14
  pLookup := 15
  main := rfl
  capacity := rfl
  hist := rfl
  residues := rfl
  emod := rfl
  histogram := rfl
  cyclic := rfl
  multiply := ⟨rfl,rfl,rfl,rfl⟩
  lookup := rfl

def program_score_procs : LightWeightedScore.Procs program 2 where
  pCount := 4
  pJoint := 3
  count := program_count_procs
  main := rfl
  joint := rfl

def program_minimum_procs : LightPrimeMinimum.Procs program 1 where
  pScore := 2
  score := program_score_procs
  main := rfl

def program_procs : Procs program 0 where
  pMinimum := 1
  minimum := program_minimum_procs
  main := rfl

theorem program_meets
    {μ : ℕ → ℤ} {a b c nA nB nC N aux s levels free maxMod U Y : ℕ}
    (primes : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hs : 0 < s)
    (ha : a+nA ≤ free) (hb : b+nB ≤ free) (hc : c+nC ≤ free)
    (haux : aux+s ≤ free)
    (hnA : nA ≤ N) (hnB : nB ≤ N) (hnC : nC ≤ N)
    (hspace : space free maxMod N U levels ≤ lim.space)
    (hword : (LightWeightedScore.word maxMod N s U : ℤ) ≤ lim.word)
    (hd : d+Nat.clog 2 maxMod+6 ≤ lim.depth)
    (hA : ∀ i < nA, |μ (a+i)| ≤ (U : ℤ))
    (hB : ∀ i < nB, |μ (b+i)| ≤ (U : ℤ))
    (hC : ∀ i < nC, |μ (c+i)| ≤ (U : ℤ))
    (hread : ∀ i < s, μ (aux+i) = (primes i : ℤ))
    (hprime : ∀ i < s, Nat.Prime (primes i))
    (hinj : ∀ i < s, ∀ j < s, primes i = primes j → i = j)
    (hhi : ∀ i < s, primes i ≤ Y)
    (hmax : Y^(levels+1) ≤ maxMod) :
    Meets lim program 0 d [a,b,c,nA,nB,nC,N,aux,s,levels,free] μ
      (time maxMod nA nB nC s U levels)
      (fun r μ' =>
        r = (modulus primes s nA nB nC
          (fun j => μ (a+j)) (fun j => μ (b+j)) (fun j => μ (c+j)) levels : ℤ) ∧
        (∀ i ≤ levels, μ' (free+i) = (modulus primes s nA nB nC
          (fun j => μ (a+j)) (fun j => μ (b+j)) (fun j => μ (c+j)) i : ℤ)) ∧
        Kept μ μ' free) :=
  program_procs.meets primes hw hs ha hb hc haux hnA hnB hnC hspace hword hd
    hA hB hC hread hprime hinj hhi hmax

end ThreeSum.LightPrimeChain
end

section
/-! unit: Submission.ThreeSum.BandWeightedScore (from Submission/Submission/ThreeSum/BandWeightedScore.lean) -/

/-!
# The aggregate weighted score of physical band-owner candidates

Each flagged owner contributes the score of its three actual truncated
bands. Owner multiplicities are retained. The contraction and initial bound
therefore apply to the same quadratic catalog that the program scans.
-/

namespace ThreeSum.BandWeightedScore

open BandCandidateRows Finset
open scoped BigOperators

set_option maxHeartbeats 1600000
set_option maxRecDepth 8000

def length (n g a : ℕ) : ℕ := min g (n-a*g)

theorem length_le (n g a : ℕ) : length n g a ≤ g := min_le_left _ _

theorem length_eq_partition (n g a : ℕ) :
    length n g a=BandPartition.stop n g a-BandPartition.start g a := by
  unfold length BandPartition.stop BandPartition.start
  rw [Nat.add_mul,Nat.one_mul]
  omega

theorem position_lt {n g a i : ℕ} (hi : i < length n g a) : a*g+i < n := by
  have hh := min_le_right g (n-a*g)
  unfold length at hi
  omega

theorem end_le {n g a : ℕ} (ha : a*g ≤ n) : a*g+length n g a ≤ n := by
  have hh := min_le_right g (n-a*g)
  unfold length
  omega

def block (primes : ℕ → ℕ) (s q nA nB nC g : ℕ)
    (A B C : ℕ → ℤ) (r : Record) : ℕ :=
  if r.flag=1 then
    WeightedScore.score primes s q (length nA g r.a) (length nB g r.b) (length nC g r.c)
      (fun i => A (r.a*g+i)) (fun i => B (r.b*g+i)) (fun i => C (r.c*g+i))
  else 0

def partialScore (primes : ℕ → ℕ) (s q nA nB nC g : ℕ)
    (A B C : ℕ → ℤ) (rs : List Record) (k : ℕ) : ℕ :=
  ∑ i ∈ range k, block primes s q nA nB nC g A B C (rs.getD i default)

def score (primes : ℕ → ℕ) (s q nA nB nC g : ℕ)
    (A B C : ℕ → ℤ) (rs : List Record) : ℕ :=
  partialScore primes s q nA nB nC g A B C rs rs.length

@[simp] theorem partialScore_zero (primes : ℕ → ℕ) (s q nA nB nC g : ℕ)
    (A B C : ℕ → ℤ) (rs : List Record) : partialScore primes s q nA nB nC g A B C rs 0=0 := by
  simp [partialScore]

theorem partialScore_succ (primes : ℕ → ℕ) (s q nA nB nC g : ℕ)
    (A B C : ℕ → ℤ) (rs : List Record) (k : ℕ) :
    partialScore primes s q nA nB nC g A B C rs (k+1)=
      partialScore primes s q nA nB nC g A B C rs k+
        block primes s q nA nB nC g A B C (rs.getD k default) := sum_range_succ _ _

theorem block_bound (primes : ℕ → ℕ) (s q nA nB nC g : ℕ)
    (A B C : ℕ → ℤ) (r : Record)
    (hprime : ∀ i < s, Nat.Prime (primes i))
    (hinj : ∀ i < s, ∀ j < s, primes i=primes j → i=j) :
    block primes s q nA nB nC g A B C r ≤ s*g^3 := by
  unfold block
  split_ifs
  · rw [WeightedScore.score_eq_remaining _ _ _ _ _ _ _ _ _ hprime hinj]
    have hh := WeightedScore.remaining_le primes s q (length nA g r.a)
      (length nB g r.b) (length nC g r.c)
      (fun i => A (r.a*g+i)) (fun i => B (r.b*g+i)) (fun i => C (r.c*g+i)) s
    have hp : length nA g r.a*length nB g r.b*length nC g r.c ≤ g^3 := by
      calc
        _ ≤ g*g*g := Nat.mul_le_mul (Nat.mul_le_mul (length_le ..) (length_le ..)) (length_le ..)
        _ = _ := by ring
    exact hh.trans (Nat.mul_le_mul_left s hp)
  · omega

theorem partialScore_bound (primes : ℕ → ℕ) (s q nA nB nC g : ℕ)
    (A B C : ℕ → ℤ) (rs : List Record) (k : ℕ)
    (hprime : ∀ i < s, Nat.Prime (primes i))
    (hinj : ∀ i < s, ∀ j < s, primes i=primes j → i=j) :
    partialScore primes s q nA nB nC g A B C rs k ≤ k*(s*g^3) := by
  calc
    _ ≤ ∑ _i ∈ range k, s*g^3 := sum_le_sum fun i _ => block_bound primes s q nA nB nC g A B C _ hprime hinj
    _ = _ := by simp

theorem score_bound (primes : ℕ → ℕ) (s q nA nB nC g : ℕ)
    (A B C : ℕ → ℤ) (rs : List Record)
    (hprime : ∀ i < s, Nat.Prime (primes i))
    (hinj : ∀ i < s, ∀ j < s, primes i=primes j → i=j) :
    score primes s q nA nB nC g A B C rs ≤ rs.length*(s*g^3) :=
  partialScore_bound primes s q nA nB nC g A B C rs rs.length hprime hinj

theorem block_congr {primes : ℕ → ℕ} {s q nA nB nC g : ℕ}
    {A A' B B' C C' : ℕ → ℤ} (r : Record)
    (hA : ∀ i < nA, A i=A' i) (hB : ∀ i < nB, B i=B' i) (hC : ∀ i < nC, C i=C' i) :
    block primes s q nA nB nC g A B C r=block primes s q nA nB nC g A' B' C' r := by
  unfold block
  split_ifs
  · exact LightPrimeMinimum.score_congr
      (fun i hi => hA _ (position_lt hi)) (fun i hi => hB _ (position_lt hi))
      (fun i hi => hC _ (position_lt hi))
  · rfl

theorem score_congr {primes : ℕ → ℕ} {s q nA nB nC g : ℕ}
    {A A' B B' C C' : ℕ → ℤ} (rs : List Record)
    (hA : ∀ i < nA, A i=A' i) (hB : ∀ i < nB, B i=B' i) (hC : ∀ i < nC, C i=C' i) :
    score primes s q nA nB nC g A B C rs=score primes s q nA nB nC g A' B' C' rs := by
  unfold score partialScore
  exact sum_congr rfl fun i _ => block_congr (rs.getD i default) hA hB hC

theorem sum_blocks_le_log (primes : ℕ → ℕ) (s q nA nB nC g y U : ℕ)
    (A B C : ℕ → ℤ) (r : Record) (hy : 1 < y)
    (hprime : ∀ i < s, Nat.Prime (primes i))
    (hinj : ∀ i < s, ∀ j < s, primes i=primes j → i=j)
    (hlo : ∀ i < s, y ≤ primes i)
    (hA : ∀ i < nA, |A i| ≤ (U : ℤ)) (hB : ∀ i < nB, |B i| ≤ (U : ℤ))
    (hC : ∀ i < nC, |C i| ≤ (U : ℤ)) :
    (∑ i ∈ range s, block primes s (q*primes i) nA nB nC g A B C r) ≤
      Nat.log y (3*U)*block primes s q nA nB nC g A B C r := by
  unfold block
  by_cases hf : r.flag=1
  · simp only [if_pos hf]
    exact LightPrimeChain.sum_scores_le_log primes s q _ _ _ _ _ _ y (3*U) hy hprime hinj hlo
      (LightPrimeChain.difference_bound (fun i hi => hA _ (position_lt hi))
        (fun i hi => hB _ (position_lt hi)) (fun i hi => hC _ (position_lt hi)))
  · simp [hf]

theorem sum_scores_le_log (primes : ℕ → ℕ) (s q nA nB nC g y U : ℕ)
    (A B C : ℕ → ℤ) (rs : List Record) (hy : 1 < y)
    (hprime : ∀ i < s, Nat.Prime (primes i))
    (hinj : ∀ i < s, ∀ j < s, primes i=primes j → i=j)
    (hlo : ∀ i < s, y ≤ primes i)
    (hA : ∀ i < nA, |A i| ≤ (U : ℤ)) (hB : ∀ i < nB, |B i| ≤ (U : ℤ))
    (hC : ∀ i < nC, |C i| ≤ (U : ℤ)) :
    (∑ i ∈ range s, score primes s (q*primes i) nA nB nC g A B C rs) ≤
      Nat.log y (3*U)*score primes s q nA nB nC g A B C rs := by
  unfold score partialScore
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun i _ => sum_blocks_le_log primes s q nA nB nC g y U A B C _
    hy hprime hinj hlo hA hB hC

end ThreeSum.BandWeightedScore
end

section
/-! unit: Submission.ThreeSum.BandPrimeChoice (from Submission/Submission/ThreeSum/BandPrimeChoice.lean) -/

/-!
# A common contracting modulus for the complete band-owner catalog

The same deterministic first-minimum rule is applied to the sum of every
flagged owner's score. These are joint choices for all bands, rather than
independent moduli whose contractions could not be combined.
-/

namespace ThreeSum.BandPrimeChoice

open BandCandidateRows BandWeightedScore Finset
open scoped BigOperators

set_option maxHeartbeats 1400000
set_option maxRecDepth 8000

def candidateScore (primes : ℕ → ℕ) (s q nA nB nC g : ℕ)
    (A B C : ℕ → ℤ) (rs : List Record) (i : ℕ) : ℤ :=
  (score primes s (q*primes i) nA nB nC g A B C rs : ℤ)

def chosenIndex (primes : ℕ → ℕ) (s q nA nB nC g : ℕ)
    (A B C : ℕ → ℤ) (rs : List Record) : ℕ :=
  LightMinimum.least (candidateScore primes s q nA nB nC g A B C rs) s

def chosenPrime (primes : ℕ → ℕ) (s q nA nB nC g : ℕ)
    (A B C : ℕ → ℤ) (rs : List Record) : ℕ :=
  primes (chosenIndex primes s q nA nB nC g A B C rs)

theorem chosenIndex_lt (primes : ℕ → ℕ) {s q nA nB nC g : ℕ}
    (A B C : ℕ → ℤ) (rs : List Record) (hs : 0 < s) :
    chosenIndex primes s q nA nB nC g A B C rs < s := LightMinimum.least_lt _ hs

theorem chosenPrime_min (primes : ℕ → ℕ) (s q nA nB nC g : ℕ)
    (A B C : ℕ → ℤ) (rs : List Record) {i : ℕ} (hi : i < s) :
    score primes s (q*chosenPrime primes s q nA nB nC g A B C rs) nA nB nC g A B C rs ≤
      score primes s (q*primes i) nA nB nC g A B C rs := by
  have hh := LightMinimum.least_value_le (candidateScore primes s q nA nB nC g A B C rs) s i hi
  dsimp only [candidateScore] at hh
  exact_mod_cast hh

theorem chosenPrime_contracts (primes : ℕ → ℕ) (s q nA nB nC g y U : ℕ)
    (A B C : ℕ → ℤ) (rs : List Record) (hy : 1 < y)
    (hprime : ∀ i < s, Nat.Prime (primes i))
    (hinj : ∀ i < s, ∀ j < s, primes i=primes j → i=j)
    (hlo : ∀ i < s, y ≤ primes i)
    (hA : ∀ i < nA, |A i| ≤ (U : ℤ)) (hB : ∀ i < nB, |B i| ≤ (U : ℤ))
    (hC : ∀ i < nC, |C i| ≤ (U : ℤ)) :
    s*score primes s (q*chosenPrime primes s q nA nB nC g A B C rs) nA nB nC g A B C rs ≤
      Nat.log y (3*U)*score primes s q nA nB nC g A B C rs := by
  calc
    _ = ∑ _i ∈ range s,
        score primes s (q*chosenPrime primes s q nA nB nC g A B C rs) nA nB nC g A B C rs := by simp
    _ ≤ ∑ i ∈ range s, score primes s (q*primes i) nA nB nC g A B C rs :=
      sum_le_sum fun i hi => chosenPrime_min primes s q nA nB nC g A B C rs (mem_range.mp hi)
    _ ≤ _ := sum_scores_le_log primes s q nA nB nC g y U A B C rs hy hprime hinj hlo hA hB hC

def modulus (primes : ℕ → ℕ) (s nA nB nC g : ℕ)
    (A B C : ℕ → ℤ) (rs : List Record) : ℕ → ℕ
  | 0 => 1
  | r+1 =>
    let q := modulus primes s nA nB nC g A B C rs r
    q*chosenPrime primes s q nA nB nC g A B C rs

theorem modulus_bounds (primes : ℕ → ℕ) {s nA nB nC g : ℕ}
    (A B C : ℕ → ℤ) (rs : List Record) (hs : 0 < s) (y Y r : ℕ)
    (hlo : ∀ i < s, y ≤ primes i) (hhi : ∀ i < s, primes i ≤ Y) :
    y^r ≤ modulus primes s nA nB nC g A B C rs r ∧
      modulus primes s nA nB nC g A B C rs r ≤ Y^r := by
  induction r with
  | zero => simp [modulus]
  | succ r ih =>
    have hidx := chosenIndex_lt (q := modulus primes s nA nB nC g A B C rs r)
      (nA := nA) (nB := nB) (nC := nC) (g := g) primes A B C rs hs
    constructor
    · simpa only [modulus,pow_succ,chosenPrime] using Nat.mul_le_mul ih.1 (hlo _ hidx)
    · simpa only [modulus,pow_succ,chosenPrime] using Nat.mul_le_mul ih.2 (hhi _ hidx)

theorem modulus_pos (primes : ℕ → ℕ) {s nA nB nC g : ℕ}
    (A B C : ℕ → ℤ) (rs : List Record) (hs : 0 < s)
    (hprime : ∀ i < s, Nat.Prime (primes i)) (r : ℕ) :
    0 < modulus primes s nA nB nC g A B C rs r := by
  have hh := (modulus_bounds (nA := nA) (nB := nB) (nC := nC) (g := g) primes A B C rs hs 1
    (Finset.sup (range s) primes) r
    (fun i hi => (hprime i hi).pos)
    (fun i hi => Finset.le_sup (mem_range.mpr hi))).1
  rw [one_pow] at hh
  omega

theorem modulus_score_bound (primes : ℕ → ℕ) (s nA nB nC g y U r : ℕ)
    (A B C : ℕ → ℤ) (rs : List Record) (hy : 1 < y)
    (hprime : ∀ i < s, Nat.Prime (primes i))
    (hinj : ∀ i < s, ∀ j < s, primes i=primes j → i=j)
    (hlo : ∀ i < s, y ≤ primes i)
    (hA : ∀ i < nA, |A i| ≤ (U : ℤ)) (hB : ∀ i < nB, |B i| ≤ (U : ℤ))
    (hC : ∀ i < nC, |C i| ≤ (U : ℤ)) :
    s^r*score primes s (modulus primes s nA nB nC g A B C rs r) nA nB nC g A B C rs ≤
      (Nat.log y (3*U))^r*score primes s 1 nA nB nC g A B C rs := by
  induction r with
  | zero => simp [modulus]
  | succ r ih =>
    let q := modulus primes s nA nB nC g A B C rs r
    have hs := chosenPrime_contracts primes s q nA nB nC g y U A B C rs hy hprime hinj hlo hA hB hC
    calc
      _ = s^r*(s*score primes s
          (q*chosenPrime primes s q nA nB nC g A B C rs) nA nB nC g A B C rs) := by
        simp only [modulus,q,pow_succ]
        ring
      _ ≤ s^r*(Nat.log y (3*U)*score primes s q nA nB nC g A B C rs) := Nat.mul_le_mul_left _ hs
      _ = Nat.log y (3*U)*(s^r*score primes s q nA nB nC g A B C rs) := by ring
      _ ≤ Nat.log y (3*U)*((Nat.log y (3*U))^r*score primes s 1 nA nB nC g A B C rs) :=
        Nat.mul_le_mul_left _ ih
      _ = _ := by ring

theorem modulus_initial_bound (primes : ℕ → ℕ) (s nA nB nC g y U r : ℕ)
    (A B C : ℕ → ℤ) (rs : List Record) (hy : 1 < y)
    (hprime : ∀ i < s, Nat.Prime (primes i))
    (hinj : ∀ i < s, ∀ j < s, primes i=primes j → i=j)
    (hlo : ∀ i < s, y ≤ primes i)
    (hA : ∀ i < nA, |A i| ≤ (U : ℤ)) (hB : ∀ i < nB, |B i| ≤ (U : ℤ))
    (hC : ∀ i < nC, |C i| ≤ (U : ℤ)) :
    s^r*score primes s (modulus primes s nA nB nC g A B C rs r) nA nB nC g A B C rs ≤
      (Nat.log y (3*U))^r*(rs.length*(s*g^3)) :=
  (modulus_score_bound primes s nA nB nC g y U r A B C rs hy hprime hinj hlo hA hB hC).trans
    (Nat.mul_le_mul_left _ (score_bound primes s 1 nA nB nC g A B C rs hprime hinj))

theorem chosenPrime_congr {primes : ℕ → ℕ} {s q nA nB nC g : ℕ}
    {A A' B B' C C' : ℕ → ℤ} (rs : List Record)
    (hA : ∀ i < nA, A i=A' i) (hB : ∀ i < nB, B i=B' i) (hC : ∀ i < nC, C i=C' i) :
    chosenPrime primes s q nA nB nC g A B C rs=chosenPrime primes s q nA nB nC g A' B' C' rs := by
  have hf : candidateScore primes s q nA nB nC g A B C rs=
      candidateScore primes s q nA nB nC g A' B' C' rs := by
    funext i
    unfold candidateScore
    rw [score_congr rs hA hB hC]
  simp only [chosenPrime,chosenIndex,hf]

theorem modulus_congr {primes : ℕ → ℕ} {s nA nB nC g : ℕ}
    {A A' B B' C C' : ℕ → ℤ} (rs : List Record)
    (hA : ∀ i < nA, A i=A' i) (hB : ∀ i < nB, B i=B' i) (hC : ∀ i < nC, C i=C' i) (r : ℕ) :
    modulus primes s nA nB nC g A B C rs r=modulus primes s nA nB nC g A' B' C' rs r := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [modulus,ih,chosenPrime_congr rs hA hB hC]

end ThreeSum.BandPrimeChoice
end

section
/-! unit: Submission.ThreeSum.LightBandPrimeDepth (from Submission/Submission/ThreeSum/LightBandPrimeDepth.lean) -/

/-!
# Compute the prescribed common-prime depth without division

The loop compares successive `4*(4*y)^(i+1)` with the radix. It returns
exactly `Nat.log (4*y) (R/4)`, including the zero-depth case. Only local
variables change, and the number of iterations is that logarithm.
-/

namespace ThreeSum.LightBandPrimeDepth

open Light

set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

def depth (R y : ℕ) : ℕ := Nat.log (4*y) (R/4)

def body : Stmt :=
  (Stmt.seq (
  .set 2 (k 0) ) (Stmt.seq (
  .set 3 ((Expr.op Op.mul (k 16 ) ( v 1))) ) (Stmt.seq (
  .while ((Cond.le (v 3 ) ( v 0))) (
    (Stmt.seq (
    .set 3 ((Expr.op Op.mul (Expr.op Op.mul (k 4 ) ( v 1 )) ( v 3))) ) (
    .set 2 ((Expr.op Op.add (v 2 ) ( k 1)))))) ) (
  .set 0 (v 2)
))))

def time (R y : ℕ) : ℕ := 30*depth R y+30
def word (R y : ℕ) : ℕ := 4*y*(R+4)+R+8

variable {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ} {R y : ℕ}

theorem meets {p : ℕ} (hp : P[p]?=some body) (hy : 0 < y)
    (hword : (word R y : ℤ) ≤ lim.word) :
    Meets lim P p d [R,y] μ (time R y)
      (fun result ν => result=(depth R y : ℤ) ∧ ν=μ) := by
  have hbase : 1 < 4*y := by omega
  have hltq := Nat.lt_pow_succ_log_self hbase (R/4)
  simp only [Nat.succ_eq_add_one] at hltq
  have hlt : R < 4*(4*y)^(depth R y+1) := by unfold depth; omega
  have hdepth : depth R y ≤ R := (Nat.log_le_self _ _).trans (Nat.div_le_self _ _)
  have hstart : (16*y : ℕ) ≤ word R y := by unfold word; nlinarith
  have hR : (R : ℤ) ≤ lim.word := (Int.ofNat_le.mpr (by unfold word; omega : R ≤ word R y)).trans hword
  have hR1Word : (R : ℤ)+1 ≤ lim.word := by
    exact_mod_cast (Int.ofNat_le.mpr (by unfold word; omega : R+1 ≤ word R y)).trans hword
  have hstartWord : ((16*y : ℕ) : ℤ) ≤ lim.word := (Int.ofNat_le.mpr hstart).trans hword
  have hdepthWord : (depth R y : ℤ) ≤ lim.word := (Int.ofNat_le.mpr hdepth).trans hR
  have hpower (i : ℕ) (hi : i ≤ depth R y) : 4*(4*y)^(i+1) ≤ word R y := by
    by_cases hz : R/4=0
    · have hi0 : i=0 := by simp only [depth,hz,Nat.log_zero_right] at hi; omega
      subst i
      simpa only [Nat.zero_add,pow_one,← Nat.mul_assoc,show 4*4=16 by decide] using hstart
    · have hiLog : i ≤ Nat.log (4*y) (R/4) := hi
      have hp := (Nat.pow_le_pow_right hbase.le hiLog).trans (Nat.pow_log_le_self _ hz)
      have h4 : 4*(4*y)^i ≤ R := by omega
      have hm := Nat.mul_le_mul_right (4*y) h4
      rw [pow_succ]
      unfold word
      nlinarith
  have hinit : 4*(4*y)^(0+1)=16*y := by ring
  have hfourWord : (4 : ℤ)*(y : ℤ) ≤ lim.word := by
    have hh : 4*y ≤ word R y := by omega
    exact_mod_cast (Int.ofNat_le.mpr hh).trans hword
  apply Meets.of_body hp
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (16*y : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine Ends.next _ (Ends.whileBlock (T := 30*depth R y+10) (fun i σ =>
    σ=⟨frame [R,y,i,(4*(4*y)^(i+1) : ℕ)],μ⟩)
    (depth R y) (by simp; rw [show (16 : ℤ)*(y : ℤ)=4*(4*(y : ℤ)) by ring]) ?round ?done (by simp; omega))
    (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
  case round =>
    rintro i _ hi rfl
    have hqne : R/4 ≠ 0 := by
      intro hz
      simp [depth,hz] at hi
    have hiLog : i+1 ≤ Nat.log (4*y) (R/4) := by change i < Nat.log (4*y) (R/4) at hi; omega
    have hpow : (4*y)^(i+1) ≤ R/4 :=
      (Nat.pow_le_pow_right hbase.le hiLog).trans (Nat.pow_log_le_self _ hqne)
    have hle : 4*(4*y)^(i+1) ≤ R := by omega
    have hic : i+1 ≤ R := by omega
    have hcurrentWord : ((4*(4*y)^(i+1) : ℕ) : ℤ) ≤ lim.word :=
      (Int.ofNat_le.mpr (hpower i (by omega))).trans hword
    have hnext : 4*y*(4*(4*y)^(i+1)) ≤ word R y := by
      have hh := Nat.mul_le_mul_left (4*y) hle
      unfold word
      nlinarith
    have hnextZ : ((4*y*(4*(4*y)^(i+1)) : ℕ) : ℤ) ≤ lim.word :=
      (Int.ofNat_le.mpr hnext).trans hword
    have heq : 4*(4*y)^(i+1+1)=4*y*(4*(4*y)^(i+1)) := by ring
    rw [heq]
    generalize 4*(4*y)^(i+1)=q at hle hnextZ hcurrentWord ⊢
    have hprodZ : (4 : ℤ)*(y : ℤ)*(q : ℤ) ≤ lim.word := by
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using hnextZ
    have hprodN : (0 : ℤ) ≤ (4 : ℤ)*(y : ℤ)*(q : ℤ) := by positivity
    exact ⟨by ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega),by ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega),by ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega),by simp [update_frame_setLocal]⟩
  case done =>
    rintro _ rfl
    have hlastWord : ((4*(4*y)^(depth R y+1) : ℕ) : ℤ) ≤ lim.word :=
      (Int.ofNat_le.mpr (hpower _ le_rfl)).trans hword
    generalize 4*(4*y)^(depth R y+1)=q at hlt hlastWord ⊢
    refine ⟨by ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega),by ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega),?_⟩
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (depth R y) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨rfl,rfl⟩

def program : Program := [body]

theorem program_meets (hy : 0 < y) (hword : (word R y : ℤ) ≤ lim.word) :
    Meets lim program 0 d [R,y] μ (time R y)
      (fun result ν => result=(depth R y : ℤ) ∧ ν=μ) := meets rfl hy hword

theorem depth_eq_primeDepth (n : ℕ) :
    depth (Scales.radix n) (Scales.primeWindow n)=Scales.primeDepth Scales.radix n := rfl

end ThreeSum.LightBandPrimeDepth
end

section
/-! unit: Submission.ThreeSum.LightBandWeightedScoreSlice (from Submission/Submission/ThreeSum/LightBandWeightedScoreSlice.lean) -/

/-! # Constant-time exact truncated band lengths for weighted-score calls -/

namespace ThreeSum.LightBandWeightedScoreSlice

open Light

set_option maxHeartbeats 900000

def body : Stmt :=
  (Stmt.seq (
  .set 3 ((Expr.op Op.mul (v 2 ) ( v 1))) ) (Stmt.seq (
  .set 4 ((Expr.op Op.sub (v 0 ) ( v 3))) ) (Stmt.seq (
  .ite ((Cond.lt (v 1 ) ( v 4))) (.set 4 (v 1)) .skip ) (
  .set 0 (v 4)
))))

def time : ℕ := 80

variable {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ}

theorem meets {pMain n g i : ℕ} (hmain : P[pMain]?=some body)
    (hg : 0 < g) (hi : i*g ≤ n) (hword : ((n+g+4 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P pMain d [n,g,i] μ time
      (fun r ν => r=(BandWeightedScore.length n g i : ℤ) ∧ ν=μ) := by
  have hnWord : (n : ℤ) ≤ lim.word := (Int.ofNat_le.mpr (show n ≤ n+g+4 by omega)).trans hword
  have hgWord : (g : ℤ) ≤ lim.word := (Int.ofNat_le.mpr (show g ≤ n+g+4 by omega)).trans hword
  have hiN : i ≤ n := (Nat.le_mul_of_pos_right i hg).trans hi
  have hiWord : (i : ℤ) ≤ lim.word := (Int.ofNat_le.mpr hiN).trans hnWord
  have hprodWord : (i : ℤ)*(g : ℤ) ≤ lim.word :=
    (by exact_mod_cast hi : (i : ℤ)*(g : ℤ) ≤ (n : ℤ)).trans hnWord
  have hprodNonneg : (0 : ℤ) ≤ (i : ℤ)*(g : ℤ) := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  apply Meets.of_body hmain
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (i*g : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (n-i*g : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.iteIffThen ((g : ℤ) < ((n-i*g : ℕ) : ℤ)) (fun hlt => ?_) (fun hlt => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      all_goals repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
  · (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (g : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (g : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨by rw [BandWeightedScore.length,min_eq_left (show g ≤ n-i*g by omega)]; rfl,rfl⟩
  · (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (n-i*g : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨by rw [BandWeightedScore.length,min_eq_right (show n-i*g ≤ g by omega)]; rfl,rfl⟩

def program : Program := [body]

theorem program_meets {n g i : ℕ}
    (hg : 0 < g) (hi : i*g ≤ n) (hword : ((n+g+4 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim program 0 d [n,g,i] μ time
      (fun r ν => r=(BandWeightedScore.length n g i : ℤ) ∧ ν=μ) :=
  meets rfl hg hi hword

end ThreeSum.LightBandWeightedScoreSlice
end

section
/-! unit: Submission.ThreeSum.ReportingHostRelocation (from Submission/Submission/ThreeSum/ReportingHostRelocation.lean) -/

/-!
# Exact relocation of closed verified procedure libraries

Every procedure call is shifted by the same list offset. The structural
execution proof preserves the exact initial/final states, runtime, memory
addresses, values, and depth budget. It permits composition of independently
verified fixed programs without assuming a new implementation contract.
-/

namespace ThreeSum.ReportingHostRelocation

open Light

@[simp] def relocate (offset : ℕ) : Stmt → Stmt
  | .skip => .skip
  | .set x e => .set x e
  | .store a e => .store a e
  | .seq s t => .seq (relocate offset s) (relocate offset t)
  | .ite c s t => .ite c (relocate offset s) (relocate offset t)
  | .while c s => .while c (relocate offset s)
  | .call p args x => .call (offset+p) args x

def program (hostProg P : Program) : Program := hostProg ++ P.map (relocate hostProg.length)

theorem lookup {P : Program} {p : ℕ} {body : Stmt} (h : P[p]? = some body) (hostProg : Program) :
    (program hostProg P)[hostProg.length+p]? = some (relocate hostProg.length body) := by
  apply getElem?_append_length_add
  rw [List.getElem?_map,h]
  rfl

theorem exec {lim : Limits} {P : Program} {d : ℕ} {s : Stmt} {σ σ' : State} {c : ℕ}
    (h : Exec lim P d s σ σ' c) (hostProg : Program) :
    Exec lim (program hostProg P) d (relocate hostProg.length s) σ σ' c := by
  induction h with
  | skip => exact .skip
  | set h => exact .set h
  | store h₁ h₂ h₃ => exact .store h₁ h₂ h₃
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | iteTrue h₁ h₂ _ ih => exact .iteTrue h₁ h₂ ih
  | iteFalse h₁ h₂ _ ih => exact .iteFalse h₁ h₂ ih
  | whileFalse h₁ h₂ => exact .whileFalse h₁ h₂
  | whileTrue h₁ h₂ _ _ ih₁ ih₂ => exact .whileTrue h₁ h₂ ih₁ ih₂
  | call h₁ h₂ h₃ _ ih => exact .call h₁ (lookup h₂ hostProg) h₃ ih

theorem ends {lim : Limits} {P : Program} {d : ℕ} {s : Stmt} {σ : State} {T : ℕ} {Q : State → Prop}
    (h : Ends lim P d s σ T Q) (hostProg : Program) :
    Ends lim (program hostProg P) d (relocate hostProg.length s) σ T Q := by
  obtain ⟨σ',c,he,hc,hq⟩ := h
  exact ⟨σ',c,exec he hostProg,hc,hq⟩

theorem meets {lim : Limits} {P : Program} {p d : ℕ} {vals : List ℤ} {μ : ℕ → ℤ}
    {T : ℕ} {R : ℤ → (ℕ → ℤ) → Prop} (h : Meets lim P p d vals μ T R) (hostProg : Program) :
    Meets lim (program hostProg P) (hostProg.length+p) d vals μ T R := by
  obtain ⟨body,hbody,he⟩ := h
  exact ⟨relocate hostProg.length body,lookup hbody hostProg,ends he hostProg⟩

end ThreeSum.ReportingHostRelocation
end

section
/-! unit: Submission.ThreeSum.LightBandWeightedScoreCell (from Submission/Submission/ThreeSum/LightBandWeightedScoreCell.lean) -/

/-!
# Compute one flagged owner's weighted modular score

The actual record supplies its three band indices. This routine computes
their truncated lengths and invokes the existing exact counting program on
those slices. An unflagged record contributes zero without a counting call.
-/

namespace ThreeSum.LightBandWeightedScoreCell

open Light BandCandidateRows BandWeightedScore

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

def body (pLength pScore : ℕ) : Stmt :=
  (Stmt.seq (
  .set 12 (M (v 7)) ) (
  .ite ((Cond.eq (v 12 ) ( k 1)))
    ((Stmt.seq (.set 13 (M ((Expr.op Op.add (v 7 ) ( k 1)))) ) (Stmt.seq (
     .set 14 (M ((Expr.op Op.add (v 7 ) ( k 2)))) ) (Stmt.seq (
     .set 15 (M ((Expr.op Op.add (v 7 ) ( k 3)))) ) (Stmt.seq (
     .call pLength [v 3,v 6,v 13] 16 ) (Stmt.seq (
     .call pLength [v 4,v 6,v 14] 17 ) (Stmt.seq (
     .call pLength [v 5,v 6,v 15] 18 ) (
     .call pScore [(Expr.op Op.add (v 0 ) ( (Expr.op Op.mul (v 13 ) ( v 6)))),(Expr.op Op.add (v 1 ) ( (Expr.op Op.mul (v 14 ) ( v 6)))),(Expr.op Op.add (v 2 ) ( (Expr.op Op.mul (v 15 ) ( v 6)))),
       v 16,v 17,v 18,v 8,v 6,v 9,v 10,v 11] 0))))))))
    (.set 0 (k 0))
))

def time (maxMod g s U : ℕ) : ℕ :=
  3*LightBandWeightedScoreSlice.time+LightWeightedScore.runtimeTime maxMod g g g s U+250

def word (maxMod nA nB nC g s U : ℕ) : ℕ :=
  LightWeightedScore.word maxMod g s U+nA+nB+nC+g+8

theorem score_time_le {nA nB nC g : ℕ} (maxMod s U : ℕ)
    (hA : nA ≤ g) (hB : nB ≤ g) (hC : nC ≤ g) :
    LightWeightedScore.runtimeTime maxMod nA nB nC s U ≤
      LightWeightedScore.runtimeTime maxMod g g g s U := by
  have hta := Nat.mul_le_mul_right (LightResidues.residueBudget U+30) hA
  have htb := Nat.mul_le_mul_right (LightResidues.residueBudget U+30) hB
  have htc := Nat.mul_le_mul_right (LightResidues.residueBudget U+30) hC
  have hc : LightModuloCounts.time maxMod nA nB nC U ≤ LightModuloCounts.time maxMod g g g U := by
    unfold LightModuloCounts.time LightResidueHistogram.time LightHistogram.histogramTime
      LightHistogram.countTime LightResidues.residuesTime LightLookupSum.time
    omega
  have hs := Nat.mul_le_mul_left s (Nat.add_le_add_right
    (Nat.add_le_add_right hc (LightWeightedScore.jointTime maxMod)) 100)
  unfold LightWeightedScore.runtimeTime LightWeightedScore.time
  omega

variable {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ}
    {a b c nA nB nC g rec q aux s free maxMod U : ℕ}

theorem meets {pMain pLength pScore : ℕ} (S : LightWeightedScore.Procs P pScore)
    (hmain : P[pMain]?=some (body pLength pScore))
    (hlength : P[pLength]?=some LightBandWeightedScoreSlice.body)
    (primes : ℕ → ℕ) (r : Record)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+Nat.clog 2 maxMod+5 ≤ lim.depth)
    (hg : 0 < g) (hq : 0 < q) (hqmax : q ≤ maxMod)
    (ha : a+nA ≤ free) (hb : b+nB ≤ free) (hc : c+nC ≤ free)
    (hrec : rec+4 ≤ free) (haux : aux+s ≤ free)
    (hspace : LightWeightedScore.space free maxMod g U ≤ lim.space)
    (hword : (word maxMod nA nB nC g s U : ℤ) ≤ lim.word)
    (hrecord : Seg μ rec r.cells) (hflag : r.flag=0 ∨ r.flag=1)
    (hvalid : r.flag=1 → r.a*g ≤ nA ∧ r.b*g ≤ nB ∧ r.c*g ≤ nC)
    (hA : ∀ i < nA, |μ (a+i)| ≤ (U : ℤ))
    (hB : ∀ i < nB, |μ (b+i)| ≤ (U : ℤ))
    (hC : ∀ i < nC, |μ (c+i)| ≤ (U : ℤ))
    (hread : ∀ i < s, μ (aux+i)=(primes i : ℤ))
    (hprime : ∀ i < s, Nat.Prime (primes i))
    (hinj : ∀ i < s, ∀ j < s, primes i=primes j → i=j)
    (hproduct : ∀ i < s, q*primes i ≤ maxMod) :
    Meets lim P pMain d [a,b,c,nA,nB,nC,g,rec,q,aux,s,free] μ (time maxMod g s U)
      (fun result ν => result=(block primes s q nA nB nC g
        (fun i => μ (a+i)) (fun i => μ (b+i)) (fun i => μ (c+i)) r : ℤ) ∧ Kept μ ν free) := by
  have hbudget (k : ℕ) (hk : k ≤ word maxMod nA nB nC g s U) : (k : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr hk).trans hword
  have hscoreWord := hbudget (LightWeightedScore.word maxMod g s U) (by unfold word; omega)
  have hlenAWord := hbudget (nA+g+4) (by unfold word; omega)
  have hlenBWord := hbudget (nB+g+4) (by unfold word; omega)
  have hlenCWord := hbudget (nC+g+4) (by unfold word; omega)
  have h1Word := hbudget 1 (by unfold word; omega)
  have hgWord := hbudget g (by unfold word; omega)
  have hflagLe : r.flag ≤ 1 := by rcases hflag with hh | hh <;> omega
  have hflagWord : (r.flag : ℤ) ≤ lim.word := (Int.ofNat_le.mpr hflagLe).trans h1Word
  have hfree : free ≤ lim.space := by
    have hh := (le_max_right _ _).trans hspace
    change free+(Nat.log 2 (maxMod+1)+2) ≤ lim.space at hh
    omega
  obtain ⟨hfRead,haRead,hbRead,hcRead⟩ := record_fields hrecord
  have hrec1Addr : ((rec : ℤ)+1).toNat=rec+1 := by omega
  have hrec2Addr : ((rec : ℤ)+2).toNat=rec+2 := by omega
  have hrec3Addr : ((rec : ℤ)+3).toNat=rec+3 := by omega
  apply Meets.of_body hmain
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (r.flag : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hfRead, ]; first | omega | (ring_nf; omega)) | omega | (simp [hfRead] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hfRead] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.iteIffThen ((r.flag : ℤ)=1) (fun hf => ?_) (fun hf => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      all_goals repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
  · have hfNat : r.flag=1 := by omega
    obtain ⟨hstartA,hstartB,hstartC⟩ := hvalid hfNat
    have hAi : r.a ≤ nA := (Nat.le_mul_of_pos_right r.a hg).trans hstartA
    have hBi : r.b ≤ nB := (Nat.le_mul_of_pos_right r.b hg).trans hstartB
    have hCi : r.c ≤ nC := (Nat.le_mul_of_pos_right r.c hg).trans hstartC
    have hAiWord := hbudget r.a (by unfold word; omega)
    have hBiWord := hbudget r.b (by unfold word; omega)
    have hCiWord := hbudget r.c (by unfold word; omega)
    have hApWord : (r.a : ℤ)*(g : ℤ) ≤ lim.word :=
      (by exact_mod_cast (show r.a*g ≤ lim.space by omega) : (r.a : ℤ)*(g : ℤ) ≤ lim.space).trans hw
    have hBpWord : (r.b : ℤ)*(g : ℤ) ≤ lim.word :=
      (by exact_mod_cast (show r.b*g ≤ lim.space by omega) : (r.b : ℤ)*(g : ℤ) ≤ lim.space).trans hw
    have hCpWord : (r.c : ℤ)*(g : ℤ) ≤ lim.word :=
      (by exact_mod_cast (show r.c*g ≤ lim.space by omega) : (r.c : ℤ)*(g : ℤ) ≤ lim.space).trans hw
    have hApN : (0 : ℤ) ≤ (r.a : ℤ)*(g : ℤ) := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    have hBpN : (0 : ℤ) ≤ (r.b : ℤ)*(g : ℤ) := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    have hCpN : (0 : ℤ) ≤ (r.c : ℤ)*(g : ℤ) := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    have hAend := end_le (g := g) hstartA
    have hBend := end_le (g := g) hstartB
    have hCend := end_le (g := g) hstartC
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (r.a : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, haRead, hrec1Addr, ]; first | omega | (ring_nf; omega)) | omega | (simp [haRead, hrec1Addr] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, haRead, hrec1Addr] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (r.b : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hbRead, hrec2Addr, ]; first | omega | (ring_nf; omega)) | omega | (simp [hbRead, hrec2Addr] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hbRead, hrec2Addr] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (r.c : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hcRead, hrec3Addr, ]; first | omega | (ring_nf; omega)) | omega | (simp [hcRead, hrec3Addr] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hcRead, hrec3Addr] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((LightBandWeightedScoreSlice.meets (d := d+1) hlength hg hstartA hlenAWord) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (LightBandWeightedScoreSlice.meets (d := d+1) hlength hg hstartA hlenAWord) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro va μ₁ ⟨hva,hmemA⟩; try with_unfolding_none refine Ends.skip ?_))
    subst μ₁
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((LightBandWeightedScoreSlice.meets (d := d+1) hlength hg hstartB hlenBWord) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (LightBandWeightedScoreSlice.meets (d := d+1) hlength hg hstartB hlenBWord) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro vb μ₂ ⟨hvb,hmemB⟩; try with_unfolding_none refine Ends.skip ?_))
    subst μ₂
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((LightBandWeightedScoreSlice.meets (d := d+1) hlength hg hstartC hlenCWord) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (LightBandWeightedScoreSlice.meets (d := d+1) hlength hg hstartC hlenCWord) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro vc μ₃ ⟨hvc,hmemC⟩; try with_unfolding_none refine Ends.skip ?_))
    subst μ₃
    have hcall := (S.meets (d := d+1) (a := a+r.a*g) (b := b+r.b*g) (c := c+r.c*g)
      (nA := length nA g r.a) (nB := length nB g r.b) (nC := length nC g r.c)
      primes hw hq hqmax (by omega) (by omega) (by omega) haux
      (length_le ..) (length_le ..) (length_le ..) hspace hscoreWord (by omega)
      (fun i hi => by rw [Nat.add_assoc]; exact hA _ (position_lt hi))
      (fun i hi => by rw [Nat.add_assoc]; exact hB _ (position_lt hi))
      (fun i hi => by rw [Nat.add_assoc]; exact hC _ (position_lt hi)) hread hprime hinj hproduct).mono_time
        (score_time_le maxMod s U (length_le ..) (length_le ..) (length_le ..))
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hcall _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hcall ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hva, hvb, hvc, ]; first | omega | (ring_nf; omega)) | omega | (simp [hva, hvb, hvc] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hva, hvb, hvc] <;> omega)
      on_goal -1 => (rintro value ν ⟨hvalue,hkeep⟩; try with_unfolding_none refine Ends.skip ?_))
    refine ⟨?_,hkeep⟩
    change value=_
    rw [hvalue,block,if_pos hfNat]
    simp only [Nat.add_assoc]
  · (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨by rw [block,if_neg (show r.flag ≠ 1 by omega)]; rfl,fun _ _ => rfl⟩

def program : Program := LightWeightedScore.program ++
  [LightBandWeightedScoreSlice.body,body 14 0]

theorem program_length : program.length=16 := rfl

def programProcs : LightWeightedScore.Procs program 0 where
  pCount := 2
  pJoint := 1
  count :=
    { pCapacity := 3, pHist := 4, pCyclic := 8, pResidues := 5, pEmod := 6,
      pHistogram := 7, pMultiply := 9, pHalf := 10, pLinear := 11, pFill := 12, pLookup := 13,
      main := rfl, capacity := rfl, hist := rfl, residues := rfl, emod := rfl,
      histogram := rfl, cyclic := rfl, multiply := ⟨rfl,rfl,rfl,rfl⟩, lookup := rfl }
  main := rfl
  joint := rfl

end ThreeSum.LightBandWeightedScoreCell
end

section
/-! unit: Submission.ThreeSum.LightBandWeightedScore (from Submission/Submission/ThreeSum/LightBandWeightedScore.lean) -/

/-!
# Actual aggregate weighted scoring over the band-owner catalog

The fixed program scans the physical four-cell records once, reuses the
same counting scratch for every flagged owner, and sums their exact scores.
Both the original arrays and complete owner catalog are retained.
-/

namespace ThreeSum.LightBandWeightedScore

open Light BandCandidateRows BandWeightedScore

set_option maxHeartbeats 2200000
set_option maxRecDepth 10000

def body (pCell : ℕ) : Stmt :=
  (Stmt.seq (
  .set 13 (k 0) ) (Stmt.seq (
  .for 14 (v 8) (
    (Stmt.seq (
    .call pCell [v 0,v 1,v 2,v 3,v 4,v 5,v 6,(Expr.op Op.add (v 7 ) ( (Expr.op Op.mul (k 4 ) ( v 14)))),v 9,v 10,v 11,v 12] 15 ) (
    .set 13 ((Expr.op Op.add (v 13 ) ( v 15)))))) ) (
  .set 0 (v 13)
)))

def program : Program := LightBandWeightedScoreCell.program ++ [body 15]

theorem program_length : program.length=17 := rfl

def time (maxMod g R s U : ℕ) : ℕ := R*(LightBandWeightedScoreCell.time maxMod g s U+100)+50

def word (maxMod nA nB nC g R s U : ℕ) : ℕ :=
  LightBandWeightedScoreCell.word maxMod nA nB nC g s U+R*(s*g^3)+R+8

def Inv (μ : ℕ → ℤ) (f : ℕ → ℕ)
    (a b c nA nB nC g recs R q aux s free i : ℕ) (σ : State) : Prop :=
  ∃ (value : ℤ) (ν : ℕ → ℤ),
    σ=⟨frame [a,b,c,nA,nB,nC,g,recs,R,q,aux,s,free,f i,i,value],ν⟩ ∧ Kept μ ν free

variable {lim : Limits} {d : ℕ} {μ : ℕ → ℤ}
    {a b c nA nB nC g recs q aux s free maxMod U : ℕ}

theorem program_meets (primes : ℕ → ℕ) (rs : List Record)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+Nat.clog 2 maxMod+6 ≤ lim.depth)
    (hg : 0 < g) (hq : 0 < q) (hqmax : q ≤ maxMod)
    (ha : a+nA ≤ free) (hb : b+nB ≤ free) (hc : c+nC ≤ free)
    (hrecs : recs+4*rs.length ≤ free) (haux : aux+s ≤ free)
    (hspace : LightWeightedScore.space free maxMod g U ≤ lim.space)
    (hword : (word maxMod nA nB nC g rs.length s U : ℤ) ≤ lim.word)
    (hrecords : Seg μ recs (cells rs))
    (hflag : ∀ r ∈ rs, r.flag=0 ∨ r.flag=1)
    (hvalid : ∀ r ∈ rs, r.flag=1 → r.a*g ≤ nA ∧ r.b*g ≤ nB ∧ r.c*g ≤ nC)
    (hA : ∀ i < nA, |μ (a+i)| ≤ (U : ℤ))
    (hB : ∀ i < nB, |μ (b+i)| ≤ (U : ℤ))
    (hC : ∀ i < nC, |μ (c+i)| ≤ (U : ℤ))
    (hread : ∀ i < s, μ (aux+i)=(primes i : ℤ))
    (hprime : ∀ i < s, Nat.Prime (primes i))
    (hinj : ∀ i < s, ∀ j < s, primes i=primes j → i=j)
    (hproduct : ∀ i < s, q*primes i ≤ maxMod) :
    Meets lim program 16 d [a,b,c,nA,nB,nC,g,recs,rs.length,q,aux,s,free] μ
      (time maxMod g rs.length s U)
      (fun result ν => result=(score primes s q nA nB nC g
        (fun i => μ (a+i)) (fun i => μ (b+i)) (fun i => μ (c+i)) rs : ℤ) ∧ Kept μ ν free) := by
  let A := fun i => μ (a+i)
  let B := fun i => μ (b+i)
  let C := fun i => μ (c+i)
  let f := partialScore primes s q nA nB nC g A B C rs
  have hf0 : f 0=0 := partialScore_zero ..
  have hbudget (k : ℕ) (hk : k ≤ word maxMod nA nB nC g rs.length s U) : (k : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr hk).trans hword
  have hcellWord := hbudget (LightBandWeightedScoreCell.word maxMod nA nB nC g s U)
    (by unfold word; omega)
  have htotalWord := hbudget (rs.length*(s*g^3)) (by unfold word; omega)
  have hfWord (i : ℕ) (hi : i ≤ rs.length) : (f i : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr ((partialScore_bound primes s q nA nB nC g A B C rs i hprime hinj).trans
      (Nat.mul_le_mul_right _ hi))).trans htotalWord
  have hfree : free ≤ lim.space := by
    have hh := (le_max_right _ _).trans hspace
    change free+(Nat.log 2 (maxMod+1)+2) ≤ lim.space at hh
    omega
  have hcall (ν : ℕ → ℤ) (i : ℕ) (hi : i < rs.length) (hkeep : Kept μ ν free) :
      Meets lim program 15 (d+1) [a,b,c,nA,nB,nC,g,recs+4*i,q,aux,s,free] ν
        (LightBandWeightedScoreCell.time maxMod g s U)
        (fun value ξ => value=(block primes s q nA nB nC g A B C (rs.getD i default) : ℤ) ∧ Kept ν ξ free) := by
    have hmem : rs.getD i default ∈ rs := by
      rw [List.getD_eq_getElem _ _ hi]
      exact List.getElem_mem hi
    have hrecordsν : Seg ν recs (cells rs) := by
      apply hrecords.congr
      intro j hj
      rw [cells_length] at hj
      exact hkeep _ (by omega)
    have hAν : ∀ j < nA, |ν (a+j)| ≤ (U : ℤ) := by
      intro j hj; rw [hkeep _ (by omega)]; exact hA j hj
    have hBν : ∀ j < nB, |ν (b+j)| ≤ (U : ℤ) := by
      intro j hj; rw [hkeep _ (by omega)]; exact hB j hj
    have hCν : ∀ j < nC, |ν (c+j)| ≤ (U : ℤ) := by
      intro j hj; rw [hkeep _ (by omega)]; exact hC j hj
    have hreadν : ∀ j < s, ν (aux+j)=(primes j : ℤ) := by
      intro j hj; rw [hkeep _ (by omega)]; exact hread j hj
    refine ((LightBandWeightedScoreCell.meets (d := d+1) (μ := ν)
      LightBandWeightedScoreCell.programProcs (pMain := 15) (pLength := 14) rfl rfl primes (rs.getD i default)
      hw (by omega) hg hq hqmax ha hb hc (by omega) haux hspace hcellWord
      (seg_record hrecordsν hi) (hflag _ hmem) (hvalid _ hmem)
      hAν hBν hCν hreadν hprime hinj hproduct).append [body 15]).mono le_rfl ?_
    rintro value ξ ⟨hvalue,hkeep'⟩
    refine ⟨hvalue.trans ?_,hkeep'⟩
    congr 1
    exact block_congr _ (fun j hj => hkeep _ (by omega))
      (fun j hj => hkeep _ (by omega)) (fun j hj => hkeep _ (by omega))
  apply Meets.of_body (p := 16) (by rfl : program[16]?=some (body 15))
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine Ends.pieceThen (Ends.for
    (T := rs.length*(LightBandWeightedScoreCell.time maxMod g s U+100)+6)
    (Q := Inv μ f a b c nA nB nC g recs rs.length q aux s free rs.length)
    (Inv μ f a b c nA nB nC g recs rs.length q aux s free) rs.length
    (LightBandWeightedScoreCell.time maxMod g s U+92) ?start ?round ?done ?bound) ?finish
  case start =>
    refine ⟨0,μ,?_,fun _ _ => rfl⟩
    simp [update_frame_setLocal,hf0]
    exact (frame_append_zeros [a,b,c,nA,nB,nC,g,recs,rs.length,q,aux,s,free,0,0] 1).symm
  case round =>
    rintro i _ hi _ ⟨old,ν,rfl,hkeep⟩
    have hsum := partialScore_succ primes s q nA nB nC g A B C rs i
    change f (i+1)=f i+block primes s q nA nB nC g A B C (rs.getD i default) at hsum
    have hfi := hfWord i (by omega)
    have hnext := hfWord (i+1) (by omega)
    have hsumWord : (f i : ℤ)+(block primes s q nA nB nC g A B C (rs.getD i default) : ℤ) ≤ lim.word := by
      rw [hsum,Nat.cast_add] at hnext
      exact hnext
    have hsumNonneg : (0 : ℤ) ≤ (f i : ℤ)+(block primes s q nA nB nC g A B C (rs.getD i default) : ℤ) :=
      add_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    simp only [List.getD] at hsumWord hsumNonneg hsum
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((hcall ν i hi hkeep) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (hcall ν i hi hkeep) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro value ξ ⟨hvalue,hkeep'⟩; try with_unfolding_none refine Ends.skip ?_))
    subst value
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (f (i+1) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hsum, ]; first | omega | (ring_nf; omega)) | omega | (simp [hsum] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hsum] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨by simp,(block primes s q nA nB nC g A B C (rs.getD i default) : ℤ),ξ,?_,?_⟩
    · simp [update_frame_setLocal]
    · exact fun j hj => (hkeep' j hj).trans (hkeep j hj)
  case done =>
    rintro _ _ H
    exact H
  case bound =>
    rintro i _ hi _ ⟨old,ν,rfl,hkeep⟩
    have hfi := hfWord i hi
    ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
  case finish =>
    rintro _ ⟨old,ν,rfl,hkeep⟩
    have hf := hfWord rs.length le_rfl
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (f rs.length : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨rfl,hkeep⟩

end ThreeSum.LightBandWeightedScore
end

section
/-! unit: Submission.ThreeSum.LightBandPrimeMinimum (from Submission/Submission/ThreeSum/LightBandPrimeMinimum.lean) -/

/-!
# Execute common-prime minimization over all owner candidates

Every candidate prime is scored by the actual aggregate band loop. The
first minimum is returned, with no supplied score array or counting oracle.
-/

namespace ThreeSum.LightBandPrimeMinimum

open Light BandCandidateRows BandWeightedScore BandPrimeChoice

set_option maxHeartbeats 2200000
set_option maxRecDepth 10000

def body (pScore : ℕ) : Stmt :=
  (Stmt.seq (
  .call pScore [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,(Expr.op Op.mul (v 9 ) ( M (v 10))),v 10,v 11,v 12] 13 ) (Stmt.seq (
  .set 14 (k 0) ) (Stmt.seq (
  .for 15 (v 11) (
    (Stmt.seq (
    .call pScore [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,
      (Expr.op Op.mul (
      v 9 ) ( M ((Expr.op Op.add (v 10 ) ( v 15))))),v 10,v 11,v 12] 16 ) (
    .ite ((Cond.lt (v 16 ) ( v 13))) ((Stmt.seq (.set 13 (v 16) ) ( .set 14 (v 15)))) .skip))) ) (
  .set 0 (M ((Expr.op Op.add (v 10 ) ( v 14))))
))))

def program : Program := LightBandWeightedScore.program ++ [body 16]

theorem program_length : program.length=18 := rfl

def time (maxMod g R s U : ℕ) : ℕ :=
  LightBandWeightedScore.time maxMod g R s U+
    s*(LightBandWeightedScore.time maxMod g R s U+140)+140

def Inv (μ : ℕ → ℤ) (f : ℕ → ℤ)
    (a b c nA nB nC g recs R q aux s free i : ℕ) (σ : State) : Prop :=
  ∃ (value : ℤ) (ν : ℕ → ℤ),
    σ=⟨frame [a,b,c,nA,nB,nC,g,recs,R,q,aux,s,free,
      f (LightMinimum.least f i),LightMinimum.least f i,i,value],ν⟩ ∧ Kept μ ν free

theorem maxMod_le_word (maxMod nA nB nC g R s U : ℕ) :
    maxMod ≤ LightBandWeightedScore.word maxMod nA nB nC g R s U := by
  unfold LightBandWeightedScore.word LightBandWeightedScoreCell.word LightWeightedScore.word
  omega

variable {lim : Limits} {d : ℕ} {μ : ℕ → ℤ}
    {a b c nA nB nC g recs q aux s free maxMod U : ℕ}

theorem program_meets (primes : ℕ → ℕ) (rs : List Record)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+Nat.clog 2 maxMod+7 ≤ lim.depth)
    (hg : 0 < g) (hq : 0 < q) (hs : 0 < s)
    (ha : a+nA ≤ free) (hb : b+nB ≤ free) (hc : c+nC ≤ free)
    (hrecs : recs+4*rs.length ≤ free) (haux : aux+s ≤ free)
    (hspace : LightWeightedScore.space free maxMod g U ≤ lim.space)
    (hword : (LightBandWeightedScore.word maxMod nA nB nC g rs.length s U : ℤ) ≤ lim.word)
    (hrecords : Seg μ recs (cells rs))
    (hflag : ∀ r ∈ rs, r.flag=0 ∨ r.flag=1)
    (hvalid : ∀ r ∈ rs, r.flag=1 → r.a*g ≤ nA ∧ r.b*g ≤ nB ∧ r.c*g ≤ nC)
    (hA : ∀ i < nA, |μ (a+i)| ≤ (U : ℤ))
    (hB : ∀ i < nB, |μ (b+i)| ≤ (U : ℤ))
    (hC : ∀ i < nC, |μ (c+i)| ≤ (U : ℤ))
    (hread : ∀ i < s, μ (aux+i)=(primes i : ℤ))
    (hprime : ∀ i < s, Nat.Prime (primes i))
    (hinj : ∀ i < s, ∀ j < s, primes i=primes j → i=j)
    (hproduct : ∀ i < s, ∀ j < s, q*primes i*primes j ≤ maxMod) :
    Meets lim program 17 d [a,b,c,nA,nB,nC,g,recs,rs.length,q,aux,s,free] μ
      (time maxMod g rs.length s U)
      (fun result ν => result=(chosenPrime primes s q nA nB nC g
        (fun i => μ (a+i)) (fun i => μ (b+i)) (fun i => μ (c+i)) rs : ℤ) ∧ Kept μ ν free) := by
  let A := fun i => μ (a+i)
  let B := fun i => μ (b+i)
  let C := fun i => μ (c+i)
  let f := candidateScore primes s q nA nB nC g A B C rs
  let ct := LightBandWeightedScore.time maxMod g rs.length s U
  have htotal : rs.length*(s*g^3) ≤ LightBandWeightedScore.word maxMod nA nB nC g rs.length s U := by
    unfold LightBandWeightedScore.word
    omega
  have htotalWord : ((rs.length*(s*g^3) : ℕ) : ℤ) ≤ lim.word := (Int.ofNat_le.mpr htotal).trans hword
  have hf (i : ℕ) : 0 ≤ f i ∧ f i ≤ lim.word := by
    constructor
    · exact Int.natCast_nonneg _
    · exact (Int.ofNat_le.mpr (score_bound primes s (q*primes i) nA nB nC g A B C rs hprime hinj)).trans htotalWord
  have hmaxWord : (maxMod : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (maxMod_le_word maxMod nA nB nC g rs.length s U)).trans hword
  have hqiMax (i : ℕ) (hi : i < s) : q*primes i ≤ maxMod :=
    (Nat.le_mul_of_pos_right _ (hprime 0 hs).pos).trans (hproduct i hi 0 hs)
  have hpiWord (i : ℕ) (hi : i < s) : (primes i : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr ((Nat.le_mul_of_pos_left (primes i) hq).trans (hqiMax i hi))).trans hmaxWord
  have hqiWord (i : ℕ) (hi : i < s) : (q : ℤ)*(primes i : ℤ) ≤ lim.word := by
    exact_mod_cast (Int.ofNat_le.mpr (hqiMax i hi)).trans hmaxWord
  have hfree : free ≤ lim.space := by
    have hh := (le_max_right _ _).trans hspace
    change free+(Nat.log 2 (maxMod+1)+2) ≤ lim.space at hh
    omega
  have hcall (ν : ℕ → ℤ) (i : ℕ) (hi : i < s) (hkeep : Kept μ ν free) :
      Meets lim program 16 (d+1) [a,b,c,nA,nB,nC,g,recs,rs.length,q*primes i,aux,s,free] ν ct
        (fun value ξ => value=f i ∧ Kept ν ξ free) := by
    have hrecordsν : Seg ν recs (cells rs) := by
      apply hrecords.congr
      intro j hj
      rw [cells_length] at hj
      exact hkeep _ (by omega)
    have hAν : ∀ j < nA, |ν (a+j)| ≤ (U : ℤ) := by
      intro j hj; rw [hkeep _ (by omega)]; exact hA j hj
    have hBν : ∀ j < nB, |ν (b+j)| ≤ (U : ℤ) := by
      intro j hj; rw [hkeep _ (by omega)]; exact hB j hj
    have hCν : ∀ j < nC, |ν (c+j)| ≤ (U : ℤ) := by
      intro j hj; rw [hkeep _ (by omega)]; exact hC j hj
    have hreadν : ∀ j < s, ν (aux+j)=(primes j : ℤ) := by
      intro j hj; rw [hkeep _ (by omega)]; exact hread j hj
    refine ((LightBandWeightedScore.program_meets (d := d+1) (μ := ν) primes rs hw (by omega)
      hg (Nat.mul_pos hq (hprime i hi).pos) (hqiMax i hi) ha hb hc hrecs haux hspace hword
      hrecordsν hflag hvalid hAν hBν hCν hreadν hprime hinj (hproduct i hi)).append [body 16]).mono le_rfl ?_
    rintro value ξ ⟨hvalue,hkeep'⟩
    refine ⟨hvalue.trans ?_,hkeep'⟩
    unfold f candidateScore
    congr 1
    exact score_congr rs (fun j hj => hkeep _ (by omega))
      (fun j hj => hkeep _ (by omega)) (fun j hj => hkeep _ (by omega))
  have hp0 := hpiWord 0 hs
  have hq0 := hqiWord 0 hs
  have hq0Nonneg : (0 : ℤ) ≤ (q : ℤ)*(primes 0 : ℤ) := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have hread0 : μ aux=(primes 0 : ℤ) := by simpa only [Nat.add_zero] using hread 0 hs
  apply Meets.of_body (p := 17) (by rfl : program[17]?=some (body 16))
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((hcall μ 0 hs (fun _ _ => rfl)) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (hcall μ 0 hs (fun _ _ => rfl)) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hread0, ct, ]; first | omega | (ring_nf; omega)) | omega | (simp [hread0, ct] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hread0, ct] <;> omega)
      on_goal -1 => (rintro value μ₁ ⟨hvalue,hkeep₁⟩; try with_unfolding_none refine Ends.skip ?_))
  subst value
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine Ends.pieceThen (Ends.for (T := s*(ct+140)+30)
    (Q := Inv μ f a b c nA nB nC g recs rs.length q aux s free s)
    (Inv μ f a b c nA nB nC g recs rs.length q aux s free) s (ct+110)
    ?start ?round ?done ?bound (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ct, ]; first | omega | (ring_nf; omega)) | omega | (simp [ct] <;> first | omega | (ring_nf; omega))))) ?finish (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ct, ]; first | omega | (ring_nf; omega)) | omega | (simp [ct] <;> first | omega | (ring_nf; omega))))
  case start =>
    refine ⟨0,μ₁,?_,hkeep₁⟩
    simp only [LightMinimum.least,update_frame_setLocal]
    exact congrArg (fun loc => (⟨loc,μ₁⟩ : State)) (frame_append_zeros _ 1).symm
  case round =>
    rintro i _ hi _ ⟨old,ν,rfl,hkeep⟩
    have hbest : LightMinimum.least f i < s := LightMinimum.least_lt_of_le f hs (by omega)
    have hpi := hpiWord i hi
    have hqi := hqiWord i hi
    have hqiNonneg : (0 : ℤ) ≤ (q : ℤ)*(primes i : ℤ) := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    have hreadν : ν (aux+i)=(primes i : ℤ) := (hkeep _ (by omega)).trans (hread i hi)
    have hfi := hf i
    have hfb := hf (LightMinimum.least f i)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((hcall ν i hi hkeep) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (hcall ν i hi hkeep) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hreadν, ct, ]; first | omega | (ring_nf; omega)) | omega | (simp [hreadν, ct] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hreadν, ct] <;> omega)
      on_goal -1 => (rintro value ξ ⟨hvalue,hkeep'⟩; try with_unfolding_none refine Ends.skip ?_))
    subst value
    have hkept : Kept μ ξ free := fun j hj => (hkeep' j hj).trans (hkeep j hj)
    refine Ends.iteLast (fun hcmp => ?_) (fun hcmp => ?_) (by ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega))
    · have hcmp' : f i < f (LightMinimum.least f i) := by simpa using hcmp
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (f i) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (i : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      refine ⟨by simp,f i,ξ,?_,hkept⟩
      simp [LightMinimum.least,hcmp',update_frame_setLocal]
    · have hcmp' : ¬ f i < f (LightMinimum.least f i) := by simpa using hcmp
      apply Ends.skip
      refine ⟨by simp,f i,ξ,?_,hkept⟩
      simp [LightMinimum.least,hcmp',update_frame_setLocal]
  case done =>
    intro σ _ H
    exact H
  case bound =>
    rintro i _ hi _ ⟨old,ν,rfl,hkeep⟩
    simp
  case finish =>
    rintro _ ⟨old,ν,rfl,hkeep⟩
    have hbest : LightMinimum.least f s < s := LightMinimum.least_lt f hs
    have hbestWord := hpiWord (LightMinimum.least f s) hbest
    have hreadBest : ν (aux+LightMinimum.least f s)=(primes (LightMinimum.least f s) : ℤ) :=
      (hkeep _ (by omega)).trans (hread _ hbest)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (primes (LightMinimum.least f s) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hreadBest, ct, ]; first | omega | (ring_nf; omega)) | omega | (simp [hreadBest, ct] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hreadBest, ct] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨by simp [chosenPrime,chosenIndex,f,A,B,C],hkeep⟩

end ThreeSum.LightBandPrimeMinimum
end

section
/-! unit: Submission.ThreeSum.LightBandPrimeChain (from Submission/Submission/ThreeSum/LightBandPrimeChain.lean) -/

/-!
# Execute one common modulus chain for all candidate owners

The loop calls the verified aggregate minimum at every level. Its output is
the same common modulus whose contraction is proved in `BandPrimeChoice`.
All prefix moduli are retained; every score computation reuses the region
beyond the prefix array.
-/

namespace ThreeSum.LightBandPrimeChain

open Light BandCandidateRows BandPrimeChoice

set_option maxHeartbeats 2200000
set_option maxRecDepth 10000

/-- Arguments: the three original sorted arrays and lengths, band size,
candidate records and count, prime array and count, levels, free address. -/
def body (pMinimum : ℕ) : Stmt :=
  (Stmt.seq (
  .set 13 (k 1) ) (Stmt.seq (
  .set 16 ((Expr.op Op.add (Expr.op Op.add (v 12 ) ( v 11 )) ( k 1))) ) (Stmt.seq (
  .store (v 12) (v 13) ) (Stmt.seq (
  .for 14 (v 11) (
    (Stmt.seq (
    .call pMinimum [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 13,v 9,v 10,v 16] 15 ) (Stmt.seq (
    .set 13 ((Expr.op Op.mul (v 13 ) ( v 15))) ) (
    .store ((Expr.op Op.add (Expr.op Op.add (v 12 ) ( v 14 )) ( k 1))) (v 13))))) ) (
  .set 0 (v 13)
)))))

def program : Program := LightBandPrimeMinimum.program ++ [body 17]

theorem program_length : program.length=19 := rfl

def time (maxMod g R s U levels : ℕ) : ℕ :=
  levels*(LightBandPrimeMinimum.time maxMod g R s U+140)+140

def space (free maxMod g U levels : ℕ) : ℕ :=
  LightWeightedScore.space (free+levels+1) maxMod g U

def Inv (μ : ℕ → ℤ) (qs : ℕ → ℕ)
    (a b c nA nB nC g recs R aux s levels free i : ℕ) (σ : State) : Prop :=
  ∃ (pval : ℤ) (ν : ℕ → ℤ),
    σ=⟨frame [a,b,c,nA,nB,nC,g,recs,R,aux,s,levels,free,
      qs i,i,pval,free+levels+1],ν⟩ ∧
    (∀ j ≤ i, ν (free+j)=(qs j : ℤ)) ∧ Kept μ ν free

variable {lim : Limits} {d : ℕ} {μ : ℕ → ℤ}
    {a b c nA nB nC g recs aux s levels free maxMod U Y : ℕ}

/-- A closed, literal program executes the common contracting prime choices.
No list of choices, precomputed scores, or semantic subroutine is supplied. -/
theorem program_meets (primes : ℕ → ℕ) (rs : List Record)
    (hw : (lim.space : ℤ) ≤ lim.word) (hs : 0 < s) (hg : 0 < g)
    (ha : a+nA ≤ free) (hb : b+nB ≤ free) (hc : c+nC ≤ free)
    (hrecs : recs+4*rs.length ≤ free) (haux : aux+s ≤ free)
    (hspace : space free maxMod g U levels ≤ lim.space)
    (hword : (LightBandWeightedScore.word maxMod nA nB nC g rs.length s U : ℤ) ≤ lim.word)
    (hd : d+Nat.clog 2 maxMod+8 ≤ lim.depth)
    (hrecords : Seg μ recs (cells rs))
    (hflag : ∀ r ∈ rs, r.flag=0 ∨ r.flag=1)
    (hvalid : ∀ r ∈ rs, r.flag=1 → r.a*g ≤ nA ∧ r.b*g ≤ nB ∧ r.c*g ≤ nC)
    (hA : ∀ i < nA, |μ (a+i)| ≤ (U : ℤ))
    (hB : ∀ i < nB, |μ (b+i)| ≤ (U : ℤ))
    (hC : ∀ i < nC, |μ (c+i)| ≤ (U : ℤ))
    (hread : ∀ i < s, μ (aux+i)=(primes i : ℤ))
    (hprime : ∀ i < s, Nat.Prime (primes i))
    (hinj : ∀ i < s, ∀ j < s, primes i=primes j → i=j)
    (hhi : ∀ i < s, primes i ≤ Y)
    (hmax : Y^(levels+1) ≤ maxMod) :
    Meets lim program 18 d [a,b,c,nA,nB,nC,g,recs,rs.length,aux,s,levels,free] μ
      (time maxMod g rs.length s U levels)
      (fun result ν =>
        result=(modulus primes s nA nB nC g
          (fun i => μ (a+i)) (fun i => μ (b+i)) (fun i => μ (c+i)) rs levels : ℤ) ∧
        (∀ i ≤ levels, ν (free+i)=(modulus primes s nA nB nC g
          (fun j => μ (a+j)) (fun j => μ (b+j)) (fun j => μ (c+j)) rs i : ℤ)) ∧
        Kept μ ν free) := by
  let A := fun i => μ (a+i)
  let B := fun i => μ (b+i)
  let C := fun i => μ (c+i)
  let qs := modulus primes s nA nB nC g A B C rs
  let ct := LightBandPrimeMinimum.time maxMod g rs.length s U
  have hwork : free+levels+1 ≤ lim.space := by
    have hh := (le_max_right _ _).trans hspace
    change free+levels+1+(Nat.log 2 (maxMod+1)+2) ≤ lim.space at hh
    omega
  have hY : 1 ≤ Y := (hprime 0 hs).one_lt.le.trans (hhi 0 hs)
  have hqpos (i : ℕ) : 0 < qs i := modulus_pos primes A B C rs hs hprime i
  have hqhi (i : ℕ) : qs i ≤ Y^i :=
    (modulus_bounds primes A B C rs hs 0 Y i (fun _ _ => Nat.zero_le _) hhi).2
  have hmaxWord : (maxMod : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (LightBandPrimeMinimum.maxMod_le_word maxMod nA nB nC g rs.length s U)).trans hword
  have hqWord (i : ℕ) (hi : i ≤ levels) : (qs i : ℤ) ≤ lim.word := by
    have hh : qs i ≤ maxMod := (hqhi i).trans
      ((Nat.pow_le_pow_right hY (by omega : i ≤ levels+1)).trans hmax)
    exact (Int.ofNat_le.mpr hh).trans hmaxWord
  have hproducts (i : ℕ) (hi : i < levels) :
      ∀ j < s, ∀ k < s, qs i*primes j*primes k ≤ maxMod := by
    intro j hj k hk
    calc
      _ ≤ Y^i*Y*Y := Nat.mul_le_mul (Nat.mul_le_mul (hqhi i) (hhi j hj)) (hhi k hk)
      _ = Y^(i+2) := by simp [pow_succ]
      _ ≤ Y^(levels+1) := Nat.pow_le_pow_right hY (by omega)
      _ ≤ maxMod := hmax
  apply Meets.of_body (p := 18) (by rfl : program[18]?=some (body 17))
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen 1 ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (free+levels+1) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen free (1 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine Ends.pieceThen (Ends.for (T := levels*(ct+140)+20)
    (Q := Inv μ qs a b c nA nB nC g recs rs.length aux s levels free levels)
    (Inv μ qs a b c nA nB nC g recs rs.length aux s levels free) levels (ct+110)
    ?start ?round ?done ?bound (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ct, ]; first | omega | (ring_nf; omega)) | omega | (simp [ct] <;> first | omega | (ring_nf; omega))))) ?finish (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ct, ]; first | omega | (ring_nf; omega)) | omega | (simp [ct] <;> first | omega | (ring_nf; omega))))
  case start =>
    refine ⟨0,Function.update μ free (1 : ℤ),?_,?_,?_⟩
    · simp [qs,modulus,update_frame_setLocal]
    · intro j hj
      have hj0 : j=0 := by omega
      simp [hj0,qs,modulus]
    · intro j hj
      exact Function.update_of_ne (by omega) _ _
  case round =>
    rintro i _ hi _ ⟨pval,ν,rfl,hwritten,hkept⟩
    have hrecordsν : Seg ν recs (cells rs) := by
      apply hrecords.congr
      intro j hj
      rw [cells_length] at hj
      exact hkept _ (by omega)
    have hAν : ∀ j < nA, |ν (a+j)| ≤ (U : ℤ) := by
      intro j hj; rw [hkept _ (by omega)]; exact hA j hj
    have hBν : ∀ j < nB, |ν (b+j)| ≤ (U : ℤ) := by
      intro j hj; rw [hkept _ (by omega)]; exact hB j hj
    have hCν : ∀ j < nC, |ν (c+j)| ≤ (U : ℤ) := by
      intro j hj; rw [hkept _ (by omega)]; exact hC j hj
    have hreadν : ∀ j < s, ν (aux+j)=(primes j : ℤ) := by
      intro j hj; exact (hkept _ (by omega)).trans (hread j hj)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (((LightBandPrimeMinimum.program_meets (d := d+1) (q := qs i) (free := free+levels+1) primes rs hw (by omega) hg (hqpos i) hs (by omega) (by omega) (by omega) (by omega) (by omega) hspace hword hrecordsν hflag hvalid hAν hBν hCν hreadν hprime hinj (hproducts i hi)).append [body 17]) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen ((LightBandPrimeMinimum.program_meets (d := d+1) (q := qs i) (free := free+levels+1) primes rs hw (by omega) hg (hqpos i) hs (by omega) (by omega) (by omega) (by omega) (by omega) hspace hword hrecordsν hflag hvalid hAν hBν hCν hreadν hprime hinj (hproducts i hi)).append [body 17]) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ct, ]; first | omega | (ring_nf; omega)) | omega | (simp [ct] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, ct] <;> omega)
      on_goal -1 => (rintro result ν₁ ⟨hresult,hkeep₁⟩; try with_unfolding_none refine Ends.skip ?_))
    have hchosen : chosenPrime primes s (qs i) nA nB nC g
        (fun j => ν (a+j)) (fun j => ν (b+j)) (fun j => ν (c+j)) rs=
        chosenPrime primes s (qs i) nA nB nC g A B C rs :=
      chosenPrime_congr rs (fun j hj => hkept _ (by omega))
        (fun j hj => hkept _ (by omega)) (fun j hj => hkept _ (by omega))
    rw [hchosen] at hresult
    subst result
    have hnext := hqWord (i+1) (by omega)
    have hprodWord : (qs i : ℤ)*(chosenPrime primes s (qs i) nA nB nC g A B C rs : ℤ) ≤
        lim.word := by simpa only [qs,modulus,Nat.cast_mul] using hnext
    have hprodNonneg : (0 : ℤ) ≤
        (qs i : ℤ)*(chosenPrime primes s (qs i) nA nB nC g A B C rs : ℤ) := by positivity
    dsimp only [qs] at hprodWord hprodNonneg
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (qs (i+1)) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, qs, modulus, ct, ]; first | omega | (ring_nf; omega)) | omega | (simp [qs, modulus, ct] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, qs, modulus, ct] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (free+i+1) (qs (i+1)) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ct, ]; first | omega | (ring_nf; omega)) | omega | (simp [ct] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, ct] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨by simp,chosenPrime primes s (qs i) nA nB nC g A B C rs,
      Function.update ν₁ (free+i+1) (qs (i+1) : ℤ),?_,?_,?_⟩
    · simp [update_frame_setLocal]
    · intro j hj
      by_cases heq : j=i+1
      · simp [heq,Nat.add_assoc]
      · rw [Function.update_of_ne (by omega)]
        exact (hkeep₁ _ (by omega)).trans (hwritten j (by omega))
    · intro j hj
      rw [Function.update_of_ne (by omega)]
      exact (hkeep₁ _ (by omega)).trans (hkept j hj)
  case done =>
    intro σ _ H
    exact H
  case bound =>
    rintro i _ hi _ ⟨pval,ν,rfl,hwritten,hkept⟩
    simp
  case finish =>
    rintro _ ⟨pval,ν,rfl,hwritten,hkept⟩
    have hfinal := hqWord levels le_rfl
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (qs levels) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ct, ]; first | omega | (ring_nf; omega)) | omega | (simp [ct] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, ct] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨by simp [qs,A,B,C],hwritten,hkept⟩

end ThreeSum.LightBandPrimeChain
end

section
/-! unit: Submission.ThreeSum.LightPrimality (from Submission/Submission/ThreeSum/LightPrimality.lean) -/

/-!
# A costed elementary primality test

For `2 ≤ n`, this fixed program tests the integers from 2 through `n-1`
using the verified division-free remainder procedure. The deliberately
elementary running time is suitable for a subpolynomial prime window.
-/

namespace ThreeSum.LightPrimality

open Light LightResidues

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

def flag (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => if i+2 ∣ n then 0 else flag n i

theorem flag_zero_or_one (n i : ℕ) : flag n i = 0 ∨ flag n i = 1 := by
  induction i with
  | zero => simp [flag]
  | succ i ih =>
      unfold flag
      split
      · exact Or.inl rfl
      · exact ih

theorem flag_le_one (n i : ℕ) : flag n i ≤ 1 := by
  rcases flag_zero_or_one n i with h | h <;> omega

theorem flag_eq_one_iff (n i : ℕ) : flag n i = 1 ↔ ∀ j < i, ¬ j+2 ∣ n := by
  induction i with
  | zero => simp [flag]
  | succ i ih =>
      by_cases hd : i+2 ∣ n
      · simp only [flag,if_pos hd,zero_ne_one,false_iff]
        intro h
        exact h i (by omega) hd
      · rw [flag,if_neg hd,ih]
        constructor
        · intro h j hj
          by_cases hji : j < i
          · exact h j hji
          · have heq : j = i := by omega
            simpa only [heq] using hd
        · intro h j hj
          exact h j (by omega)

theorem prime_iff_flag_eq_one {n : ℕ} (hn : 2 ≤ n) :
    Nat.Prime n ↔ flag n (n-2) = 1 := by
  rw [Nat.prime_def_lt',flag_eq_one_iff]
  constructor
  · intro h j hj
    exact h.2 (j+2) (by omega) (by omega)
  · intro h
    refine ⟨hn,?_⟩
    intro m hm2 hmn
    have hh := h (m-2) (by omega)
    simpa only [Nat.sub_add_cancel hm2] using hh

def answer (n : ℕ) : ℕ := if Nat.Prime n then 1 else 0

theorem flag_eq_answer {n : ℕ} (hn : 2 ≤ n) : flag n (n-2) = answer n := by
  by_cases hp : Nat.Prime n
  · simp [answer,hp,(prime_iff_flag_eq_one hn).mp hp]
  · have hne := mt (prime_iff_flag_eq_one hn).mpr hp
    have hf := flag_zero_or_one n (n-2)
    simp only [answer,if_neg hp]
    omega

/-- Arguments: the integer to test and a scratch pointer. -/
def body (pEmod : ℕ) : Stmt :=
  (Stmt.seq (
  .set 2 (k 1) ) (Stmt.seq (
  .for 3 ((Expr.op Op.sub (v 0 ) ( k 2))) (
    (Stmt.seq (
    .call pEmod [v 0,(Expr.op Op.add (v 3 ) ( k 2)),v 1] 4 ) (
    .ite ((Cond.eq (v 4 ) ( k 0))) (.set 2 (k 0)) .skip))) ) (
  .set 0 (v 2)
)))

def time (n maxValue : ℕ) : ℕ := (n-2)*(residueBudget maxValue+70)+70

theorem time_le_uniform {n maxValue : ℕ} (hn : n ≤ maxValue) :
    time n maxValue ≤ time maxValue maxValue := by
  unfold time
  exact Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hn 2)) _

def Inv (μ : ℕ → ℤ) (n free i : ℕ) (σ : State) : Prop :=
  ∃ (rval : ℤ) (ν : ℕ → ℤ),
    σ = ⟨frame [(n : ℤ),free,flag n i,i,rval],ν⟩ ∧ Kept μ ν free

variable {lim : Limits} {P : Program} {d : ℕ}

theorem meets {pMain pEmod : ℕ}
    (hmain : P[pMain]? = some (body pEmod))
    (hem : P[pEmod]? = some emodBody)
    {μ : ℕ → ℤ} {n free maxValue : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d < lim.depth)
    (hn : 2 ≤ n) (hmax : n ≤ maxValue)
    (hspace : free+(Nat.log 2 (maxValue+1)+2) ≤ lim.space)
    (hword : (8*maxValue+16 : ℕ) ≤ lim.word) :
    Meets lim P pMain d [n,free] μ (time n maxValue)
      (fun r μ' => r = (answer n : ℤ) ∧ Kept μ μ' free) := by
  have hwordZ : (8*(maxValue : ℤ)+16) ≤ lim.word := by exact_mod_cast hword
  have hnWord : (n : ℤ) ≤ lim.word := by omega
  have hrounds : ((n-2 : ℕ) : ℤ) = (n : ℤ)-2 := by omega
  have hx : |(n : ℤ)| ≤ (maxValue : ℤ) := by simpa using Int.ofNat_le.mpr hmax
  apply Meets.of_body hmain
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen 1 ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine Ends.pieceThen (Ends.for (T := (n-2)*(residueBudget maxValue+70)+20)
    (Q := Inv μ n free (n-2)) (Inv μ n free) (n-2) (residueBudget maxValue+50)
    ?_ ?_ ?_ ?_ (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))) ?_
  · refine ⟨0,μ,?_,fun _ _ => rfl⟩
    simp only [flag,update_frame_setLocal]
    exact congrArg (fun loc => (⟨loc,μ⟩ : State)) (frame_append_zeros _ 1).symm
  · rintro i _ hi _ ⟨rval,ν,rfl,hkept⟩
    have hm : i+2 ≤ maxValue := by omega
    have hmWord : ((i+2 : ℕ) : ℤ) ≤ lim.word := by omega
    have hf := flag_le_one n i
    have hpre : Emod.Pre lim (i+2) maxValue free := ⟨by omega,hw,by push_cast; omega,hspace⟩
    have ht := emodTime_le (p := i+2) hx
    simp only [Int.natAbs_natCast] at ht
    unfold emodTime residueBudget at ht
    have hlog : Nat.log 2 (1+maxValue) = Nat.log 2 (maxValue+1) := by rw [Nat.add_comm]
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((emod_meets (d := d+1) (x := (n : ℤ)) hem hpre hx) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (emod_meets (d := d+1) (x := (n : ℤ)) hem hpre hx) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, residueBudget, ]; first | omega | (ring_nf; omega)) | omega | (simp [residueBudget] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, residueBudget] <;> omega)
      on_goal -1 => (rintro result ν₁ ⟨hresult,hkeep₁⟩; try with_unfolding_none refine Ends.skip ?_))
    subst result
    have hkept₁ : Kept μ ν₁ free := fun j hj => (hkeep₁ j hj).trans (hkept j hj)
    refine Ends.iteLast (fun hdiv => ?_) (fun hnot => ?_) (by ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega))
      (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, residueBudget, ]; first | omega | (ring_nf; omega)) | omega | (simp [residueBudget] <;> first | omega | (ring_nf; omega))))
    · have hdiv' : i+2 ∣ n := by
        have hh : (n : ℤ) % ((i+2 : ℕ) : ℤ) = 0 := by simpa using hdiv
        exact Int.natCast_dvd_natCast.mp (Int.dvd_of_emod_eq_zero hh)
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen 0 ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, residueBudget, ]; first | omega | (ring_nf; omega)) | omega | (simp [residueBudget] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, residueBudget] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      refine ⟨by simp,(n : ℤ)%((i+2 : ℕ) : ℤ),ν₁,?_,hkept₁⟩
      simp [flag,hdiv',update_frame_setLocal]
    · have hnot' : ¬ i+2 ∣ n := by
        intro hh
        apply hnot
        have he := Int.emod_eq_zero_of_dvd (Int.natCast_dvd_natCast.mpr hh)
        simpa using he
      apply Ends.skip
      refine ⟨by simp,(n : ℤ)%((i+2 : ℕ) : ℤ),ν₁,?_,hkept₁⟩
      simp [flag,hnot',update_frame_setLocal]
  · intro σ _ hI
    exact hI
  · rintro i _ hi _ ⟨rval,ν,rfl,hkept⟩
    ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
  · rintro σ ⟨rval,ν,rfl,hkept⟩
    have hf := flag_le_one n (n-2)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (flag n (n-2)) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨by simp [flag_eq_answer hn],hkept⟩

structure Procs (P : Program) (pMain : ℕ) where
  pEmod : ℕ
  main : P[pMain]? = some (body pEmod)
  emod : P[pEmod]? = some emodBody

theorem Procs.meets {pMain : ℕ} (S : Procs P pMain)
    {μ : ℕ → ℤ} {n free maxValue : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d < lim.depth)
    (hn : 2 ≤ n) (hmax : n ≤ maxValue)
    (hspace : free+(Nat.log 2 (maxValue+1)+2) ≤ lim.space)
    (hword : (8*maxValue+16 : ℕ) ≤ lim.word) :
    Meets lim P pMain d [n,free] μ (time maxValue maxValue)
      (fun r μ' => r = (answer n : ℤ) ∧ Kept μ μ' free) := by
  exact (LightPrimality.meets S.main S.emod hw hd hn hmax hspace hword).mono
    (time_le_uniform hmax) (fun _ _ h => h)

def program : Program := [body 1,emodBody]

def program_procs : Procs program 0 where
  pEmod := 1
  main := rfl
  emod := rfl

theorem program_meets
    {μ : ℕ → ℤ} {n free maxValue : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d < lim.depth)
    (hn : 2 ≤ n) (hmax : n ≤ maxValue)
    (hspace : free+(Nat.log 2 (maxValue+1)+2) ≤ lim.space)
    (hword : (8*maxValue+16 : ℕ) ≤ lim.word) :
    Meets lim program 0 d [n,free] μ (time maxValue maxValue)
      (fun r μ' => r = (answer n : ℤ) ∧ Kept μ μ' free) :=
  program_procs.meets hw hd hn hmax hspace hword

end ThreeSum.LightPrimality
end

section
/-! unit: Submission.ThreeSum.LightPrimePool (from Submission/Submission/ThreeSum/LightPrimePool.lean) -/

/-!
# Executing the candidate prime pool

This fixed program scans the integers in `(y,4*y]`, invokes the concrete
trial-division procedure, and writes every prime exactly once in increasing
order. The returned length and written array are the exact candidate pool
used by the contraction and auxiliary-weight theorems.
-/

namespace ThreeSum.LightPrimePool

open Light

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

def scanned (y : ℕ) : ℕ → List ℕ
  | 0 => []
  | i+1 =>
    if Nat.Prime (y+i+1) then scanned y i ++ [y+i+1] else scanned y i

theorem prefix_length_le (y i : ℕ) : (scanned y i).length ≤ i := by
  induction i with
  | zero => simp [scanned]
  | succ i ih =>
      unfold scanned
      split
      · simp only [List.length_append,List.length_singleton]
        omega
      · omega

theorem mem_prefix {y i p : ℕ} :
    p ∈ scanned y i ↔ Nat.Prime p ∧ y < p ∧ p ≤ y+i := by
  induction i with
  | zero => simp only [scanned,List.not_mem_nil,false_iff]; omega
  | succ i ih =>
      by_cases hp : Nat.Prime (y+i+1)
      · simp only [scanned,if_pos hp,List.mem_append,List.mem_singleton,ih]
        constructor
        · rintro (⟨hpr,hlo,hhi⟩ | rfl)
          · exact ⟨hpr,hlo,by omega⟩
          · exact ⟨hp,by omega,by omega⟩
        · rintro ⟨hpr,hlo,hhi⟩
          by_cases heq : p = y+i+1
          · exact Or.inr heq
          · exact Or.inl ⟨hpr,hlo,by omega⟩
      · simp only [scanned,if_neg hp,ih]
        constructor
        · rintro ⟨hpr,hlo,hhi⟩
          exact ⟨hpr,hlo,by omega⟩
        · rintro ⟨hpr,hlo,hhi⟩
          have hne : p ≠ y+i+1 := fun heq => hp (heq ▸ hpr)
          exact ⟨hpr,hlo,by omega⟩

theorem prefix_increasing (y i : ℕ) : (scanned y i).Pairwise (· < ·) := by
  induction i with
  | zero => simp [scanned]
  | succ i ih =>
      unfold scanned
      split
      · rw [List.pairwise_append]
        refine ⟨ih,by simp,?_⟩
        intro a ha b hb
        have hb' : b = y+i+1 := by simpa using hb
        have ha' := (mem_prefix.mp ha).2.2
        omega
      · exact ih

theorem prefix_nodup (y i : ℕ) : (scanned y i).Nodup :=
  (prefix_increasing y i).imp (fun h => Nat.ne_of_lt h)

def values (y : ℕ) : List ℕ := scanned y (3*y)
def size (y : ℕ) : ℕ := (values y).length
def prime (y i : ℕ) : ℕ := (values y).getD i 0

theorem values_increasing (y : ℕ) : (values y).Pairwise (· < ·) := prefix_increasing y (3*y)
theorem values_nodup (y : ℕ) : (values y).Nodup := prefix_nodup y (3*y)
theorem size_le (y : ℕ) : size y ≤ 3*y := prefix_length_le y (3*y)

theorem mem_values {y p : ℕ} :
    p ∈ values y ↔ Nat.Prime p ∧ y < p ∧ p ≤ 4*y := by
  rw [values,mem_prefix]
  constructor
  · rintro ⟨hp,hlo,hhi⟩
    exact ⟨hp,hlo,by omega⟩
  · rintro ⟨hp,hlo,hhi⟩
    exact ⟨hp,hlo,by omega⟩

theorem values_toFinset (y : ℕ) : (values y).toFinset = PrimeDensity.candidates y := by
  ext p
  simp only [List.mem_toFinset,mem_values,PrimeDensity.mem_candidates]

theorem size_eq_card (y : ℕ) : size y = (PrimeDensity.candidates y).card := by
  rw [← values_toFinset,List.toFinset_card_of_nodup (values_nodup y)]
  rfl

theorem prime_mem {y i : ℕ} (hi : i < size y) : prime y i ∈ values y := by
  unfold prime
  rw [List.getD_eq_getElem _ _ hi]
  exact List.mem_of_getElem rfl

theorem prime_spec {y i : ℕ} (hi : i < size y) :
    Nat.Prime (prime y i) ∧ y < prime y i ∧ prime y i ≤ 4*y :=
  mem_values.mp (prime_mem hi)

theorem prime_injective {y i j : ℕ} (hi : i < size y) (hj : j < size y)
    (heq : prime y i = prime y j) : i = j :=
  (List.getD_inj hi hj (values_nodup y)).mp heq

theorem prime_strictly_increasing {y i j : ℕ}
    (hi : i < size y) (hj : j < size y) (hij : i < j) : prime y i < prime y j := by
  unfold prime
  rw [List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hj]
  exact List.pairwise_iff_getElem.mp (values_increasing y) i j hi hj hij

theorem values_nonempty {y : ℕ} (hy : 0 < y) : values y ≠ [] := by
  obtain ⟨p,hp,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul y hy.ne'
  have hmem : p ∈ values y := mem_values.mpr ⟨hp,hlo,by omega⟩
  intro heq
  simpa only [heq,List.not_mem_nil] using hmem

theorem size_pos {y : ℕ} (hy : 0 < y) : 0 < size y :=
  List.length_pos_iff.mpr (values_nonempty hy)

theorem prime_zero_le {y i : ℕ} (hi : i < size y) : prime y 0 ≤ prime y i := by
  by_cases heq : i = 0
  · simp [heq]
  · exact (prime_strictly_increasing (by omega) hi (by omega)).le

theorem prime_zero_le_mem {y p : ℕ} (hp : p ∈ values y) : prime y 0 ≤ p := by
  obtain ⟨i,hi,heq⟩ := List.mem_iff_getElem.mp hp
  have hm := prime_zero_le (y := y) (i := i) hi
  simpa only [prime,List.getD_eq_getElem _ _ hi,heq] using hm

theorem prime_zero_spec {y : ℕ} (hy : 0 < y) :
    Nat.Prime (prime y 0) ∧ y < prime y 0 ∧ prime y 0 ≤ 2*y := by
  have hp := prime_spec (size_pos hy)
  obtain ⟨p,hpr,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul y hy.ne'
  have hmem : p ∈ values y := mem_values.mpr ⟨hpr,hlo,by omega⟩
  exact ⟨hp.1,hp.2.1,(prime_zero_le_mem hmem).trans hhi⟩

theorem auxiliarySet_eq_candidates (y : ℕ) :
    WeightedScore.auxiliarySet (prime y) (size y) = PrimeDensity.candidates y := by
  rw [← values_toFinset]
  ext p
  simp only [WeightedScore.auxiliarySet,Finset.mem_image,Finset.mem_range,List.mem_toFinset]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact prime_mem hi
  · intro hp
    obtain ⟨i,hi,heq⟩ := List.mem_iff_getElem.mp hp
    refine ⟨i,hi,?_⟩
    simpa only [prime,List.getD_eq_getElem _ _ hi] using heq

/-- Arguments: lower endpoint and first free address. The output occupies
at most `3*y` cells; the primality helper reuses the scratch beyond them. -/
def body (pTest : ℕ) : Stmt :=
  (Stmt.seq (
  .set 2 (k 0) ) (Stmt.seq (
  .set 6 ((Expr.op Op.add (v 1 ) ( (Expr.op Op.mul (k 3 ) ( v 0))))) ) (Stmt.seq (
  .for 3 ((Expr.op Op.mul (k 3 ) ( v 0))) (
    (Stmt.seq (
    .set 4 ((Expr.op Op.add (Expr.op Op.add (v 0 ) ( v 3 )) ( k 1))) ) (Stmt.seq (
    .call pTest [v 4,v 6] 5 ) (
    .ite ((Cond.eq (v 5 ) ( k 1))) (
      (Stmt.seq (
      .store ((Expr.op Op.add (v 1 ) ( v 2))) (v 4) ) (
      .set 2 ((Expr.op Op.add (v 2 ) ( k 1)))))) .skip)))) ) (
  .set 0 (v 2)
))))

def time (y : ℕ) : ℕ := 3*y*(LightPrimality.time (4*y) (4*y)+100)+100
def space (free y : ℕ) : ℕ := free+3*y+(Nat.log 2 (4*y+1)+2)
def word (y : ℕ) : ℕ := 32*y+16

def Inv (μ : ℕ → ℤ) (y free i : ℕ) (σ : State) : Prop :=
  ∃ (cval rval : ℤ) (ν : ℕ → ℤ),
    σ = ⟨frame [(y : ℤ),free,(scanned y i).length,i,cval,rval,free+3*y],ν⟩ ∧
      SegN ν free (scanned y i) ∧ Kept μ ν free

structure Procs (P : Program) (pMain : ℕ) where
  pTest : ℕ
  test : LightPrimality.Procs P pTest
  main : P[pMain]? = some (body pTest)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem Procs.meets {pMain : ℕ} (S : Procs P pMain)
    {μ : ℕ → ℤ} {y free : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+1 < lim.depth)
    (hy : 0 < y) (hspace : space free y ≤ lim.space)
    (hword : (word y : ℤ) ≤ lim.word) :
    Meets lim P pMain d [y,free] μ (time y)
      (fun r μ' => r = (size y : ℤ) ∧ SegN μ' free (values y) ∧ Kept μ μ' free) := by
  let ct := LightPrimality.time (4*y) (4*y)
  have hwork : free+3*y ≤ lim.space := by unfold space at hspace; omega
  have hwordZ : 32*(y : ℤ)+16 ≤ lim.word := by exact_mod_cast hword
  have htestword : (8*(4*y)+16 : ℕ) ≤ lim.word := by
    have hh : 8*(4*y)+16 = word y := by unfold word; ring
    rw [hh]
    exact hword
  apply Meets.of_body S.main
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen 0 ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (free+3*y) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine Ends.pieceThen (Ends.for (T := 3*y*(ct+100)+20)
    (Q := Inv μ y free (3*y)) (Inv μ y free) (3*y) (ct+80)
    ?_ ?_ ?_ ?_ (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ct, ]; first | omega | (ring_nf; omega)) | omega | (simp [ct] <;> first | omega | (ring_nf; omega))))) ?_ (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ct, ]; first | omega | (ring_nf; omega)) | omega | (simp [ct] <;> first | omega | (ring_nf; omega))))
  · refine ⟨0,0,μ,?_,?_,fun _ _ => rfl⟩
    · simp [scanned,update_frame_setLocal]
    · simp [scanned,SegN]
  · rintro i _ hi _ ⟨cval,rval,ν,rfl,hseg,hkept⟩
    have hlen := prefix_length_le y i
    have hcmin : 2 ≤ y+i+1 := by omega
    have hcmax : y+i+1 ≤ 4*y := by omega
    have hcword : ((y+i+1 : ℕ) : ℤ) ≤ lim.word := by omega
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (y+i+1) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ct, ]; first | omega | (ring_nf; omega)) | omega | (simp [ct] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, ct] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((S.test.meets (d := d+1) (n := y+i+1) (free := free+3*y) hw hd hcmin hcmax hspace htestword) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (S.test.meets (d := d+1) (n := y+i+1) (free := free+3*y) hw hd hcmin hcmax hspace htestword) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ct, ]; first | omega | (ring_nf; omega)) | omega | (simp [ct] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, ct] <;> omega)
      on_goal -1 => (rintro result ν₁ ⟨hresult,hkeep₁⟩; try with_unfolding_none refine Ends.skip ?_))
    subst result
    have hseg₁ : SegN ν₁ free (scanned y i) := by
      apply hseg.congr
      intro j hj
      simp only [List.length_map] at hj
      exact hkeep₁ _ (by omega)
    have hkept₁ : Kept μ ν₁ free := fun j hj => (hkeep₁ j (by omega)).trans (hkept j hj)
    refine Ends.iteLast (fun ht => ?_) (fun hf => ?_) (by ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega))
      (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ct, ]; first | omega | (ring_nf; omega)) | omega | (simp [ct] <;> first | omega | (ring_nf; omega))))
    · have hp : Nat.Prime (y+i+1) := by
        by_contra hn
        simpa [LightPrimality.answer,hn] using ht
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (free+(scanned y i).length) (y+i+1) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ct, ]; first | omega | (ring_nf; omega)) | omega | (simp [ct] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, ct] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen ((scanned y i).length+1) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ct, ]; first | omega | (ring_nf; omega)) | omega | (simp [ct] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, ct] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      refine ⟨by simp,y+i+1,LightPrimality.answer (y+i+1),
        Function.update ν₁ (free+(scanned y i).length) ((y+i+1 : ℕ) : ℤ),?_,?_,?_⟩
      · simp [scanned,hp,update_frame_setLocal]
      · simpa only [scanned,if_pos hp] using hseg₁.snoc (y+i+1)
      · intro j hj
        rw [Function.update_of_ne (by omega)]
        exact hkept₁ j hj
    · have hp : ¬ Nat.Prime (y+i+1) := by
        intro hp
        apply hf
        simp [LightPrimality.answer,hp]
      apply Ends.skip
      refine ⟨by simp,y+i+1,LightPrimality.answer (y+i+1),ν₁,?_,?_,hkept₁⟩
      · simp [scanned,hp,update_frame_setLocal]
      · simpa only [scanned,if_neg hp] using hseg₁
  · intro σ _ hI
    exact hI
  · rintro i _ hi _ ⟨cval,rval,ν,rfl,hseg,hkept⟩
    ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
  · rintro σ ⟨cval,rval,ν,rfl,hseg,hkept⟩
    have hlen := prefix_length_le y (3*y)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen ((scanned y (3*y)).length) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ct, ]; first | omega | (ring_nf; omega)) | omega | (simp [ct] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, ct] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨by simp [size,values],hseg,hkept⟩

def program : Program := [body 1,LightPrimality.body 2,emodBody]

def program_procs : Procs program 0 where
  pTest := 1
  test := ⟨2,rfl,rfl⟩
  main := rfl

theorem program_meets
    {μ : ℕ → ℤ} {y free : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+1 < lim.depth)
    (hy : 0 < y) (hspace : space free y ≤ lim.space)
    (hword : (word y : ℤ) ≤ lim.word) :
    Meets lim program 0 d [y,free] μ (time y)
      (fun r μ' => r = (size y : ℤ) ∧ SegN μ' free (values y) ∧ Kept μ μ' free) :=
  program_procs.meets hw hd hy hspace hword

end ThreeSum.LightPrimePool
end

section
/-! unit: Submission.ThreeSum.LightBandPrimeConstruction (from Submission/Submission/ThreeSum/LightBandPrimeConstruction.lean) -/

/-!
# Construct the prime pool and common contracting modulus from band records

The fixed host constructs the candidate prime array, then executes the
aggregate modulus chain on every owner record. The physical prime array and
every prefix modulus remain available to the encoder and reporting stages.
-/

namespace ThreeSum.LightBandPrimeConstruction

open Light BandCandidateRows

set_option maxHeartbeats 2200000
set_option maxRecDepth 10000

def modulus (y nA nB nC g : ℕ) (A B C : ℕ → ℤ) (rs : List Record) (levels : ℕ) : ℕ :=
  BandPrimeChoice.modulus (LightPrimePool.prime y) (LightPrimePool.size y)
    nA nB nC g A B C rs levels

theorem modulus_bounds {y nA nB nC g : ℕ}
    (A B C : ℕ → ℤ) (rs : List Record) (levels : ℕ) (hy : 0 < y) :
    y^levels ≤ modulus y nA nB nC g A B C rs levels ∧
      modulus y nA nB nC g A B C rs levels ≤ (4*y)^levels :=
  BandPrimeChoice.modulus_bounds (LightPrimePool.prime y) A B C rs
    (LightPrimePool.size_pos hy) y (4*y) levels
    (fun i hi => (LightPrimePool.prime_spec hi).2.1.le)
    (fun i hi => (LightPrimePool.prime_spec hi).2.2)

theorem modulus_score_bound {y nA nB nC g U : ℕ}
    (A B C : ℕ → ℤ) (rs : List Record) (levels : ℕ) (hy : 1 < y)
    (hA : ∀ i < nA, |A i| ≤ (U : ℤ))
    (hB : ∀ i < nB, |B i| ≤ (U : ℤ))
    (hC : ∀ i < nC, |C i| ≤ (U : ℤ)) :
    (LightPrimePool.size y)^levels * BandWeightedScore.score
      (LightPrimePool.prime y) (LightPrimePool.size y)
      (modulus y nA nB nC g A B C rs levels) nA nB nC g A B C rs ≤
      (Nat.log y (3*U))^levels * BandWeightedScore.score
        (LightPrimePool.prime y) (LightPrimePool.size y) 1 nA nB nC g A B C rs :=
  BandPrimeChoice.modulus_score_bound (LightPrimePool.prime y) (LightPrimePool.size y)
    nA nB nC g y U levels A B C rs hy (fun i hi => (LightPrimePool.prime_spec hi).1)
    (fun i hi j hj heq => LightPrimePool.prime_injective hi hj heq)
    (fun i hi => (LightPrimePool.prime_spec hi).2.1.le) hA hB hC

/-- Arrays and lengths, band size, records and length, window, levels, free. -/
def body (pPool pChain : ℕ) : Stmt :=
  (Stmt.seq (
  .call pPool [v 9,v 11] 12 ) (Stmt.seq (
  .set 13 ((Expr.op Op.add (v 11 ) ( (Expr.op Op.mul (k 3 ) ( v 9))))) ) (
  .call pChain [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 11,v 12,v 10,v 13] 0
)))

def program : Program := ReportingHostRelocation.program
  LightPrimePool.program LightBandPrimeChain.program ++ [body 0 21]

theorem program_length : program.length=23 := rfl

def time (maxMod g R y U levels : ℕ) : ℕ :=
  LightPrimePool.time y+
    LightBandPrimeChain.time maxMod g R (LightPrimePool.size y) U levels+140

def space (free maxMod g y U levels : ℕ) : ℕ :=
  max (LightPrimePool.space free y)
    (LightBandPrimeChain.space (free+3*y) maxMod g U levels)

def word (maxMod nA nB nC g R y U : ℕ) : ℕ :=
  max (LightPrimePool.word y)
    (LightBandWeightedScore.word maxMod nA nB nC g R (LightPrimePool.size y) U)

variable {lim : Limits} {d : ℕ} {μ : ℕ → ℤ}
    {a b c nA nB nC g recs y levels free maxMod U : ℕ}

theorem program_meets (rs : List Record)
    (hw : (lim.space : ℤ) ≤ lim.word) (hy : 0 < y) (hg : 0 < g)
    (ha : a+nA ≤ free) (hb : b+nB ≤ free) (hc : c+nC ≤ free)
    (hrecs : recs+4*rs.length ≤ free)
    (hspace : space free maxMod g y U levels ≤ lim.space)
    (hword : (word maxMod nA nB nC g rs.length y U : ℤ) ≤ lim.word)
    (hd : d+Nat.clog 2 maxMod+9 ≤ lim.depth)
    (hrecords : Seg μ recs (cells rs))
    (hflag : ∀ r ∈ rs, r.flag=0 ∨ r.flag=1)
    (hvalid : ∀ r ∈ rs, r.flag=1 → r.a*g ≤ nA ∧ r.b*g ≤ nB ∧ r.c*g ≤ nC)
    (hA : ∀ i < nA, |μ (a+i)| ≤ (U : ℤ))
    (hB : ∀ i < nB, |μ (b+i)| ≤ (U : ℤ))
    (hC : ∀ i < nC, |μ (c+i)| ≤ (U : ℤ))
    (hmax : (4*y)^(levels+1) ≤ maxMod) :
    Meets lim program 22 d [a,b,c,nA,nB,nC,g,recs,rs.length,y,levels,free] μ
      (time maxMod g rs.length y U levels)
      (fun result ν =>
        result=(modulus y nA nB nC g
          (fun j => μ (a+j)) (fun j => μ (b+j)) (fun j => μ (c+j)) rs levels : ℤ) ∧
        SegN ν free (LightPrimePool.values y) ∧
        (∀ i ≤ levels, ν (free+3*y+i)=(modulus y nA nB nC g
          (fun j => μ (a+j)) (fun j => μ (b+j)) (fun j => μ (c+j)) rs i : ℤ)) ∧
        Kept μ ν free) := by
  have hpoolSpace : LightPrimePool.space free y ≤ lim.space := (le_max_left _ _).trans hspace
  have hchainSpace : LightBandPrimeChain.space (free+3*y) maxMod g U levels ≤ lim.space :=
    (le_max_right _ _).trans hspace
  have hpoolWord : (LightPrimePool.word y : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (le_max_left _ _)).trans hword
  have hchainWord : (LightBandWeightedScore.word maxMod nA nB nC g rs.length (LightPrimePool.size y) U : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (le_max_right _ _)).trans hword
  have hpoolEnd : free+3*y ≤ lim.space := by unfold LightPrimePool.space at hpoolSpace; omega
  have hsize := LightPrimePool.size_le y
  apply Meets.of_body (p := 22) (by rfl : program[22]?=some (body 0 21))
  unfold body time
  have hp := ((LightPrimePool.program_meets (d := d+1) (μ := μ) (y := y) (free := free)
    hw (by omega) hy hpoolSpace hpoolWord).append
      (LightBandPrimeChain.program.map (ReportingHostRelocation.relocate 3))).append [body 0 21]
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hp _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hp ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro count μ₁ ⟨hcount,hpool,hkeep₁⟩; try with_unfolding_none refine Ends.skip ?_))
  subst count
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (free+3*y) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  have hrecords₁ : Seg μ₁ recs (cells rs) := by
    apply hrecords.congr
    intro j hj
    rw [cells_length] at hj
    exact hkeep₁ _ (by omega)
  have hA₁ : ∀ i < nA, |μ₁ (a+i)| ≤ (U : ℤ) := by
    intro i hi; rw [hkeep₁ _ (by omega)]; exact hA i hi
  have hB₁ : ∀ i < nB, |μ₁ (b+i)| ≤ (U : ℤ) := by
    intro i hi; rw [hkeep₁ _ (by omega)]; exact hB i hi
  have hC₁ : ∀ i < nC, |μ₁ (c+i)| ≤ (U : ℤ) := by
    intro i hi; rw [hkeep₁ _ (by omega)]; exact hC i hi
  have hread : ∀ i < LightPrimePool.size y, μ₁ (free+i)=(LightPrimePool.prime y i : ℤ) :=
    fun i hi => hpool.read hi
  have hc := (ReportingHostRelocation.meets
    (LightBandPrimeChain.program_meets (d := d+1) (μ := μ₁) (aux := free) (free := free+3*y)
      (Y := 4*y) (LightPrimePool.prime y) rs hw (LightPrimePool.size_pos hy) hg
      (by omega) (by omega) (by omega) (by omega) (by omega) hchainSpace hchainWord (by omega)
      hrecords₁ hflag hvalid hA₁ hB₁ hC₁ hread
      (fun i hi => (LightPrimePool.prime_spec hi).1)
      (fun i hi j hj heq => LightPrimePool.prime_injective hi hj heq)
      (fun i hi => (LightPrimePool.prime_spec hi).2.2) hmax) LightPrimePool.program).append [body 0 21]
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hc ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro result ν ⟨hresult,hprefix,hkeep₂⟩; try with_unfolding_none refine Ends.skip ?_))
  have hmod (i : ℕ) :
      BandPrimeChoice.modulus (LightPrimePool.prime y) (LightPrimePool.size y) nA nB nC g
        (fun j => μ₁ (a+j)) (fun j => μ₁ (b+j)) (fun j => μ₁ (c+j)) rs i=
      modulus y nA nB nC g (fun j => μ (a+j)) (fun j => μ (b+j)) (fun j => μ (c+j)) rs i :=
    BandPrimeChoice.modulus_congr rs (fun j hj => hkeep₁ _ (by omega))
      (fun j hj => hkeep₁ _ (by omega)) (fun j hj => hkeep₁ _ (by omega)) i
  refine ⟨?_,?_,?_,?_⟩
  · change result=_
    rw [hresult,hmod levels]
  · apply hpool.congr
    intro i hi
    simp only [List.length_map] at hi
    change i < LightPrimePool.size y at hi
    exact hkeep₂ _ (by omega)
  · intro i hi
    change ν (free+3*y+i)=_
    rw [hprefix i hi,hmod i]
  · intro i hi
    exact (hkeep₂ i (by omega)).trans (hkeep₁ i hi)

end ThreeSum.LightBandPrimeConstruction
end

section
/-! unit: Submission.ThreeSum.LightBandPrimeSetup (from Submission/Submission/ThreeSum/LightBandPrimeSetup.lean) -/

/-!
# Compute the chain depth and construct the common owner modulus

Only the original arrays, candidate records, radix and prime window are
inputs. The host computes the prescribed depth, generates its own prime
pool and executes the common minimum chain, retaining all prefix moduli.
-/

namespace ThreeSum.LightBandPrimeSetup

open Light BandCandidateRows

set_option maxHeartbeats 1600000
set_option maxRecDepth 9000

def body (pDepth pConstruct : ℕ) : Stmt :=
  (Stmt.seq (
  .call pDepth [v 9,v 10] 12 ) (
  .call pConstruct [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 10,v 12,v 11] 0
))

def program : Program := ReportingHostRelocation.program
  LightBandPrimeDepth.program LightBandPrimeConstruction.program ++ [body 0 23]

theorem program_length : program.length=25 := rfl

def time (maxMod g count M y U : ℕ) : ℕ := LightBandPrimeDepth.time M y+
  LightBandPrimeConstruction.time maxMod g count y U (LightBandPrimeDepth.depth M y)+100

def space (free maxMod g M y U : ℕ) : ℕ :=
  LightBandPrimeConstruction.space free maxMod g y U (LightBandPrimeDepth.depth M y)

def word (maxMod nA nB nC g count M y U : ℕ) : ℕ :=
  max (LightBandPrimeDepth.word M y)
    (LightBandPrimeConstruction.word maxMod nA nB nC g count y U)

variable {lim : Limits} {d : ℕ} {μ : ℕ → ℤ}
    {a b c nA nB nC g recs M y free maxMod U : ℕ}

theorem program_meets (rs : List Record)
    (hw : (lim.space : ℤ) ≤ lim.word) (hy : 0 < y) (hg : 0 < g)
    (ha : a+nA ≤ free) (hb : b+nB ≤ free) (hc : c+nC ≤ free)
    (hrecs : recs+4*rs.length ≤ free)
    (hspace : space free maxMod g M y U ≤ lim.space)
    (hword : (word maxMod nA nB nC g rs.length M y U : ℤ) ≤ lim.word)
    (hd : d+Nat.clog 2 maxMod+10 ≤ lim.depth)
    (hrecords : Seg μ recs (cells rs))
    (hflag : ∀ r ∈ rs, r.flag=0 ∨ r.flag=1)
    (hvalid : ∀ r ∈ rs, r.flag=1 → r.a*g ≤ nA ∧ r.b*g ≤ nB ∧ r.c*g ≤ nC)
    (hA : ∀ i < nA, |μ (a+i)| ≤ (U : ℤ))
    (hB : ∀ i < nB, |μ (b+i)| ≤ (U : ℤ))
    (hC : ∀ i < nC, |μ (c+i)| ≤ (U : ℤ))
    (hmax : (4*y)^(LightBandPrimeDepth.depth M y+1) ≤ maxMod) :
    Meets lim program 24 d [a,b,c,nA,nB,nC,g,recs,rs.length,M,y,free] μ
      (time maxMod g rs.length M y U)
      (fun result ν =>
        result=(LightBandPrimeConstruction.modulus y nA nB nC g
          (fun j => μ (a+j)) (fun j => μ (b+j)) (fun j => μ (c+j)) rs
            (LightBandPrimeDepth.depth M y) : ℤ) ∧
        SegN ν free (LightPrimePool.values y) ∧
        (∀ i ≤ LightBandPrimeDepth.depth M y,
          ν (free+3*y+i)=(LightBandPrimeConstruction.modulus y nA nB nC g
            (fun j => μ (a+j)) (fun j => μ (b+j)) (fun j => μ (c+j)) rs i : ℤ)) ∧
        Kept μ ν free) := by
  have hdWord : (LightBandPrimeDepth.word M y : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (le_max_left _ _)).trans hword
  have hcWord : (LightBandPrimeConstruction.word maxMod nA nB nC g rs.length y U : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (le_max_right _ _)).trans hword
  apply Meets.of_body (p := 24) (by rfl : program[24]?=some (body 0 23))
  unfold body time
  have hD := ((LightBandPrimeDepth.program_meets (d := d+1) (μ := μ) hy hdWord).append
    (LightBandPrimeConstruction.program.map (ReportingHostRelocation.relocate 1))).append [body 0 23]
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hD _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hD ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro levels μ₁ ⟨hlevels,hmem⟩; try with_unfolding_none refine Ends.skip ?_))
  subst μ₁
  have hC := (ReportingHostRelocation.meets
    (LightBandPrimeConstruction.program_meets (d := d+1) (μ := μ)
      (a := a) (b := b) (c := c) (y := y) (levels := LightBandPrimeDepth.depth M y)
      rs hw hy hg ha hb hc hrecs hspace hcWord (by omega)
      hrecords hflag hvalid hA hB hC hmax) LightBandPrimeDepth.program).append [body 0 23]
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hC _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hC ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hlevels, ]; first | omega | (ring_nf; omega)) | omega | (simp [hlevels] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hlevels] <;> omega)
      on_goal -1 => (rintro result ν hresult; try with_unfolding_none refine Ends.skip ?_))
  exact hresult

end ThreeSum.LightBandPrimeSetup
end

section
/-! unit: Submission.ThreeSum.BandRawA (from Submission/Submission/ThreeSum/BandRawA.lean) -/

/-!
# Exact A-value incidences of the physical band-owner catalog

Each successful owner contributes only its A band. Labels retain the
physical owner slot and the coordinate in the retained sorted A array.
Equal values and equal triples in different owner slots remain distinct.
-/

namespace ThreeSum.BandRawA

open BandCandidateRows BandEnumeration BandPartition

set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

structure Label where
  owner : ℕ
  position : ℕ
  deriving DecidableEq, Inhabited

def bandLength (n g a : ℕ) : ℕ := stop n g a-start g a

theorem bandLength_eq_min (n g a : ℕ) : bandLength n g a=min g (n-start g a) := by
  unfold bandLength stop start
  simp only [Nat.add_mul,Nat.one_mul]
  omega

def row (n g owner : ℕ) (r : Record) : List Label :=
  if r.flag=1 then
    (List.range (bandLength n g r.a)).map (fun j => ⟨owner,start g r.a+j⟩)
  else []

def firstRows (n g : ℕ) (rs : List Record) (i : ℕ) : List Label :=
  (List.range i).flatMap fun owner => row n g owner (rs.getD owner default)

def items (n g : ℕ) (rs : List Record) : List Label := firstRows n g rs rs.length

def count (n g : ℕ) (rs : List Record) (i : ℕ) : ℕ := (firstRows n g rs i).length

def values (f : ℕ → ℤ) (ls : List Label) : List ℤ := ls.map (fun l => f l.position)
def ownerLabels (ls : List Label) : List ℤ := ls.map (fun l => (l.owner : ℤ))
def positionLabels (ls : List Label) : List ℤ := ls.map (fun l => (l.position : ℤ))

theorem row_length (n g owner : ℕ) (r : Record) :
    (row n g owner r).length=if r.flag=1 then bandLength n g r.a else 0 := by
  unfold row
  split_ifs <;> simp

theorem row_length_le (n g owner : ℕ) (r : Record) : (row n g owner r).length ≤ g := by
  rw [row_length]
  split_ifs
  · exact BandPartition.length_le n g r.a
  · omega

theorem row_getElem {n g owner j : ℕ} {r : Record} (hj : j < (row n g owner r).length) :
    (row n g owner r)[j]=⟨owner,start g r.a+j⟩ := by
  unfold row at hj ⊢
  split_ifs with hf
  · simp only [List.getElem_map,List.getElem_range]
  · simp [hf] at hj

@[simp] theorem firstRows_zero (n g : ℕ) (rs : List Record) : firstRows n g rs 0=[] := rfl

theorem firstRows_succ (n g : ℕ) (rs : List Record) (i : ℕ) :
    firstRows n g rs (i+1)=firstRows n g rs i++row n g i (rs.getD i default) := by
  simp only [firstRows,List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]

@[simp] theorem count_zero (n g : ℕ) (rs : List Record) : count n g rs 0=0 := rfl

theorem count_succ (n g : ℕ) (rs : List Record) (i : ℕ) :
    count n g rs (i+1)=count n g rs i+(row n g i (rs.getD i default)).length := by
  simp only [count,firstRows_succ,List.length_append]

theorem count_mono (n g : ℕ) (rs : List Record) : Monotone (count n g rs) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [count_succ]
  omega

theorem count_bound (n g : ℕ) (rs : List Record) (i : ℕ) : count n g rs i ≤ g*i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [count_succ]
    have hh := row_length_le n g i (rs.getD i default)
    nlinarith

theorem items_length_le (n g : ℕ) (rs : List Record) : (items n g rs).length ≤ g*rs.length :=
  count_bound n g rs rs.length

theorem values_length (f : ℕ → ℤ) (ls : List Label) : (values f ls).length=ls.length := List.length_map ..
theorem ownerLabels_length (ls : List Label) : (ownerLabels ls).length=ls.length := List.length_map ..
theorem positionLabels_length (ls : List Label) : (positionLabels ls).length=ls.length := List.length_map ..

theorem mem_row {n g owner : ℕ} {r : Record} {l : Label} :
    l ∈ row n g owner r ↔
      r.flag=1 ∧ l.owner=owner ∧ start g r.a ≤ l.position ∧ l.position < stop n g r.a := by
  unfold row
  by_cases hf : r.flag=1
  · rw [if_pos hf]
    constructor
    · intro hl
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
      have hj' : j < bandLength n g r.a := List.mem_range.mp hj
      refine ⟨hf,rfl,?_,?_⟩
      · change start g r.a ≤ start g r.a+j
        omega
      · change start g r.a+j < stop n g r.a
        unfold bandLength at hj'
        omega
    · rintro ⟨_,ho,hs,he⟩
      apply List.mem_map.mpr
      refine ⟨l.position-start g r.a,List.mem_range.mpr (by unfold bandLength; omega),?_⟩
      cases l
      simp only [Label.mk.injEq] at *
      exact ⟨ho.symm,by omega⟩
  · rw [if_neg hf]
    simp [hf]

theorem mem_firstRows {n g i : ℕ} {rs : List Record} {l : Label} :
    l ∈ firstRows n g rs i ↔
      l.owner < i ∧ l ∈ row n g l.owner (rs.getD l.owner default) := by
  constructor
  · intro hl
    obtain ⟨owner,ho,hl⟩ := List.mem_flatMap.mp hl
    have he := (mem_row.mp hl).2.1
    subst owner
    exact ⟨List.mem_range.mp ho,hl⟩
  · rintro ⟨ho,hl⟩
    exact List.mem_flatMap.mpr ⟨l.owner,List.mem_range.mpr ho,hl⟩

theorem position_lt {n g i : ℕ} {rs : List Record} {l : Label}
    (hl : l ∈ firstRows n g rs i) : l.position < n := by
  have hh := (mem_row.mp (mem_firstRows.mp hl).2).2.2.2
  exact hh.trans_le (stop_le n g _)

theorem owner_lt {n g : ℕ} {rs : List Record} {l : Label}
    (hl : l ∈ items n g rs) : l.owner < rs.length := (mem_firstRows.mp hl).1

theorem values_bounded {n g i U : ℕ} {rs : List Record} {f : ℕ → ℤ}
    (hf : ∀ j < n, |f j| ≤ (U : ℤ)) :
    ∀ v ∈ values f (firstRows n g rs i), |v| ≤ (U : ℤ) := by
  intro v hv
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hv
  exact hf l.position (position_lt hl)

theorem label_covers {n g s p : ℕ} {rs : List Record}
    (hs : s < rs.length) (hf : (rs.getD s default).flag=1)
    (hp : start g (rs.getD s default).a ≤ p)
    (he : p < stop n g (rs.getD s default).a) :
    (⟨s,p⟩ : Label) ∈ items n g rs :=
  mem_firstRows.mpr ⟨hs,mem_row.mpr ⟨hf,rfl,hp,he⟩⟩

theorem owner_covers {A B C : Family} {n g p : ℕ} (t : Triple A B C)
    (ht : relevant A B C t) (hp : start g t.1.val ≤ p) (he : p < stop n g t.1.val) :
    (⟨slot A B C (owner A B C t),p⟩ : Label) ∈ items n g (records A B C) := by
  have hs : slot A B C (owner A B C t) < (records A B C).length := by
    rw [records_length]
    exact slot_lt A B C _
  have hr := BandCandidateRows.owner_covers A B C t ht
  apply label_covers hs
  · rw [hr]; rfl
  · simpa only [hr,fromTriple] using hp
  · simpa only [hr,fromTriple] using he

theorem incidence_bound {A B C : Family} {n g m : ℕ}
    (hA : A.size ≤ m) (hB : B.size ≤ m) (hC : C.size ≤ m) :
    (items n g (records A B C)).length ≤ 3*m^2*g := by
  have hc := BandCandidateRows.count_bound hA hB hC
  have hi := items_length_le n g (records A B C)
  nlinarith

theorem three_lifts_bound {A B C : Family} {n g m : ℕ}
    (hA : A.size ≤ m) (hB : B.size ≤ m) (hC : C.size ≤ m) :
    3*(items n g (records A B C)).length ≤ 9*m^2*g := by
  have hh := incidence_bound (n := n) (g := g) hA hB hC
  nlinarith

end ThreeSum.BandRawA
end

section
/-! unit: Submission.ThreeSum.LightBandRawARow (from Submission/Submission/ThreeSum/LightBandRawARow.lean) -/

/-!
# One actual A-band incidence row

Values are copied from the retained sorted A segment. Parallel arrays
receive the physical owner slot and the sorted-array coordinate.
-/

namespace ThreeSum.LightBandRawARow

open Light

set_option maxHeartbeats 1400000
set_option maxRecDepth 7000

/-- Source, value output, owner output, position output, length, owner, start. -/
def body (pCopy pFill : ℕ) : Stmt :=
  (Stmt.seq (
  .call pCopy [v 0,v 1,v 4] 7 ) (Stmt.seq (
  .call pFill [v 2,v 4,v 5] 7 ) (
  pass 8 (v 4) (v 3) ((Expr.op Op.add (v 6 ) ( v 8)))
)))

def time (n : ℕ) : ℕ := copyTime n+fillTime n+30*n+100

def KeptOthers (μ ν : ℕ → ℤ) (values owners positions n : ℕ) : Prop :=
  SameOn (fun a => Outside values n a ∧ Outside owners n a ∧ Outside positions n a) μ ν

variable {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ}
    {src values owners positions n owner start : ℕ}

theorem meets {pMain pCopy pFill : ℕ}
    (hmain : P[pMain]?=some (body pCopy pFill))
    (hcopy : P[pCopy]?=some copyBody) (hfill : P[pFill]?=some fillBody)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d < lim.depth)
    (hsrc : src+n ≤ values) (hvalues : values+n ≤ owners)
    (howners : owners+n ≤ positions) (hspace : positions+n ≤ lim.space)
    (hstart : start+n ≤ lim.space) :
    Meets lim P pMain d [src,values,owners,positions,n,owner,start] μ (time n)
      (fun _ ν =>
        (∀ j < n, ν (values+j)=μ (src+j) ∧
          ν (owners+j)=(owner : ℤ) ∧ ν (positions+j)=((start+j : ℕ) : ℤ)) ∧
        KeptOthers μ ν values owners positions n) := by
  apply Meets.of_body hmain
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((copy_meets (d := d+1) (μ := μ) (src := src) (dst := values) (n := n) hcopy hw (by omega) (by omega) (Or.inl hsrc)) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (copy_meets (d := d+1) (μ := μ) (src := src) (dst := values) (n := n) hcopy hw (by omega) (by omega) (Or.inl hsrc)) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro unused ν₁ ⟨hcopied,hkeepCopy⟩; try with_unfolding_none refine Ends.skip ?_))
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((fill_meets (d := d+1) (μ := ν₁) (dst := owners) (n := n) (x := (owner : ℤ)) hfill hw (by omega)) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (fill_meets (d := d+1) (μ := ν₁) (dst := owners) (n := n) (x := (owner : ℤ)) hfill hw (by omega)) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro unused ν₂ ⟨hfilled,hkeepFill⟩; try with_unfolding_none refine Ends.skip ?_))
  refine Ends.pass (fun j => ((start+j : ℕ) : ℤ)) (fun j hj => ?_)
    ?_ hw hspace rfl rfl (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, copyTime, fillTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [copyTime, fillTime] <;> first | omega | (ring_nf; omega))))
  · ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
  · dsimp only
    constructor
    · intro j hj
      constructor
      · rw [wrote_rest (by omega),hkeepFill _ (Or.inl (by omega))]
        exact hcopied j hj
      · constructor
        · rw [wrote_rest (by omega)]
          exact (hfilled j (by simpa using hj)).trans (List.getElem_replicate ..)
        · exact wrote_done hj
    · intro a ha
      rw [wrote_rest ha.2.2,hkeepFill a ha.2.1,hkeepCopy a ha.1]

def program : Program := [body 1 2,copyBody,fillBody]

end ThreeSum.LightBandRawARow
end

section
section
/-! closure unit (cont-5): ThreeSumApsp.WordRam.Admissible, inlined here because the
00fix-05fix closure does not contain it (true home: Submission/PaperStatements.lean,
`namespace ThreeSumApsp.WordRam`, section WordRamProblems). Only `Admissible` is
referenced in this chunk (WordSize.polyBound_le); no other WordRam declaration is
needed. Verbatim from the publish tree. -/

namespace ThreeSumApsp.WordRam

/-- The word size `W` is admissible against the slope `b` for an input with the parameters `params`
(its sizes): `W` is at least `b · (⌊log₂ p₁⌋ + ⌊log₂ p₂⌋ + … + 1)`. -/
def Admissible (b : Nat) (params : List Nat) (W : Nat) : Prop :=
  b * ((params.map Nat.log2).sum + 1) ≤ W

end ThreeSumApsp.WordRam
end

/-! unit: Submission.ThreeSumApsp.Lang.WordSize (from Submission/Submission/ThreeSumApsp/Lang/WordSize.lean) -/
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/


/-!
# A polynomial bound in the parameters fits in a word

The running-time claims hold at every word size W ≥ b (log₂ p₁ + ⋯ + log₂ p_r + 1), where p₁, …, p_r
are the parameters of the instance and the slope b is chosen with the program (`Admissible`).  A
light program states its limits as a polynomial in the parameters,
`polyBound s k params` = 2^s ((p₁ + 1) ⋯ (p_r + 1))^k.

The main fact is `polyBound_le`: this bound is at most 2^W as soon as b ≥ s + k r + k.  Each factor
p + 1 is at most 2^(log₂ p + 1) (`prod_succ_le`), so with S the sum of the logarithms the bound is
at most 2^(s + k (S + r)), and s + k (S + r) ≤ (s + k r + k) (S + 1) ≤ W.
-/


namespace Light

open ThreeSumApsp.WordRam

/-- The bound 2^s · ((p₁ + 1) (p₂ + 1) ⋯)^k in the parameters of an instance. -/
def polyBound (s k : ℕ) (params : List ℕ) : ℕ := 2 ^ s * ((params.map (· + 1)).prod) ^ k

private theorem prod_succ_le (params : List ℕ) :
    (params.map (· + 1)).prod ≤ 2 ^ ((params.map Nat.log2).sum + params.length) := by
  induction params with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, List.length_cons]
    calc (p + 1) * (ps.map (· + 1)).prod
        ≤ 2 ^ (p.log2 + 1) * 2 ^ ((ps.map Nat.log2).sum + ps.length) :=
          Nat.mul_le_mul Nat.lt_log2_self ih
      _ = 2 ^ (p.log2 + (ps.map Nat.log2).sum + (ps.length + 1)) := by
          rw [← pow_add]
          congr 1
          omega

/-- At an admissible word size, words have room for a polynomial bound in the parameters, if the
slope is large enough. -/
theorem polyBound_le {b W s k r : ℕ} {params : List ℕ} (h : Admissible b params W)
    (hr : params.length ≤ r) (hb : s + k * r + k ≤ b) : polyBound s k params ≤ 2 ^ W := by
  set S := (params.map Nat.log2).sum
  have hexp : s + (S + params.length) * k ≤ W :=
    calc s + (S + params.length) * k ≤ s + (S + r) * k := by gcongr
      -- the difference is s S + k r S + k
      _ ≤ (s + k * r + k) * (S + 1) := Nat.le.intro (k := s * S + k * r * S + k) (by ring)
      _ ≤ b * (S + 1) := Nat.mul_le_mul_right _ hb
      _ ≤ W := h
  calc polyBound s k params ≤ 2 ^ s * (2 ^ (S + params.length)) ^ k :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (prod_succ_le params) k)
    _ = 2 ^ (s + (S + params.length) * k) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hexp

/-- The bound is positive. -/
theorem one_le_polyBound (s k : ℕ) (params : List ℕ) : 1 ≤ polyBound s k params := by
  have : 0 < (params.map (· + 1)).prod := List.prod_pos (by simp)
  exact Nat.mul_pos (by positivity) (by positivity)

/-- The bound grows with its first parameter. -/
theorem polyBound_cons_le {p p' : ℕ} (h : p ≤ p') (s k : ℕ) (params : List ℕ) :
    polyBound s k (p :: params) ≤ polyBound s k (p' :: params) := by
  simp only [polyBound, List.map_cons, List.prod_cons]
  gcongr

/-- The bound grows with its two exponents. -/
theorem polyBound_mono {s s' k k' : ℕ} (hs : s ≤ s') (hk : k ≤ k') (params : List ℕ) :
    polyBound s k params ≤ polyBound s' k' params := by
  have : 0 < (params.map (· + 1)).prod := List.prod_pos (by simp)
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hs) (Nat.pow_le_pow_right this hk)

/-- A number that is at most A (n + 1)^e with e ≤ k has a bound of this form in n. -/
theorem le_polyBound_of_le_pow {n A s m e k : ℕ} (he : e ≤ k) (h : m ≤ A * (n + 1) ^ e) :
    m ≤ polyBound (s + Nat.size A) k [n] := by
  have hA : A ≤ 2 ^ (s + Nat.size A) :=
    (Nat.lt_size_self A).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hn : (n + 1) ^ e ≤ (n + 1) ^ k := Nat.pow_le_pow_right (by omega) he
  have hbound : polyBound (s + Nat.size A) k [n] = 2 ^ (s + Nat.size A) * (n + 1) ^ k := by
    simp [polyBound]
  rw [hbound]
  exact h.trans (Nat.mul_le_mul hA hn)

/-- A bound in two parameters is a bound in n, of twice the degree, if both are at most n. -/
theorem polyBound_pair_le {s k p₁ p₂ n : ℕ} (h₁ : p₁ ≤ n) (h₂ : p₂ ≤ n) :
    polyBound s k [p₁, p₂] ≤ polyBound s (2 * k) [n] := by
  have hprod : (p₁ + 1) * (p₂ + 1) ≤ (n + 1) * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
  have hpair : polyBound s k [p₁, p₂] = 2 ^ s * ((p₁ + 1) * (p₂ + 1)) ^ k := by simp [polyBound]
  have hone : polyBound s (2 * k) [n] = 2 ^ s * ((n + 1) * (n + 1)) ^ k := by
    simp only [polyBound, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [← pow_two, ← pow_mul]
  rw [hpair, hone]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hprod k)

/-- A power of two times the bound is a bound of the same form. -/
theorem polyBound_mul (s s' k : ℕ) (params : List ℕ) :
    2 ^ s' * polyBound s k params = polyBound (s' + s) k params := by
  simp only [polyBound, pow_add, mul_assoc]

/-- The sum of two numbers with such bounds has such a bound. -/
theorem add_le_polyBound {a b s s' k k' : ℕ} {params : List ℕ} (ha : a ≤ polyBound s k params)
    (hb : b ≤ polyBound s' k' params) : a + b ≤ polyBound (1 + (s + s')) (k + k') params := by
  have ha' := ha.trans (polyBound_mono (Nat.le_add_right s s') (Nat.le_add_right k k') params)
  have hb' := hb.trans (polyBound_mono (Nat.le_add_left s' s) (Nat.le_add_left k' k) params)
  rw [← polyBound_mul]
  omega

end Light
end

section
/-! unit: Submission.ThreeSumApsp.Lang.Tasks (from Submission/Submission/ThreeSumApsp/Lang/Tasks.lean) -/
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/


/-!
# Problems, solvers, and the interpretation of "is solved in time T" in the light language

A *task* is a problem together with a calling convention: which arguments a procedure gets, what the
memory holds when it is called, and what the result and the memory have to be when it returns.
`Solves task P p T need` says that procedure number `p` of the program `P` solves the task within
`T` steps, if the limits of the run allow for `need`.  A reduction of the paper is a *host*: a
procedure that calls an arbitrary solver of another task.

Conventions.

* A solver gets sizes, a bound `U` on the absolute values of the numbers, the addresses of its
  arrays, and as last argument the free pointer `fr`.  All inputs and outputs lie below `fr`.  The
  solver may write its output segments and any cell from `fr` on, and no other cell.  Nothing is
  assumed about the cells from `fr` on, so a solver can be called again and again.
* A solver has to be correct for every valid bound `U` that it is given.
* A solver is a pair of a program and a procedure number.  What is proved about it holds for every
  program that begins with this program, so a host appends its own procedures.

A `Task` is a problem whose time and need depend on a size and a bound.  `TaskN` and `SolvesN` are
the same notions with a list of parameters.
-/


namespace Light

open ThreeSumApsp

/-! ## Limits -/

/-- What a run needs: the largest absolute value it forms, the number of cells it uses from the free
pointer on, and the number of levels of calls below the procedure. -/
structure Need : Type where
  word : ℕ
  cells : ℕ
  depth : ℕ

/-- The limits allow for the need of a procedure that is called at depth `d` with the free pointer
`fr`.  An address always fits in a word. -/
structure Need.Ok (r : Need) (lim : Limits) (fr d : ℕ) : Prop where
  word : (r.word : ℤ) ≤ lim.word
  cells : fr + r.cells ≤ lim.space
  space : (lim.space : ℤ) ≤ lim.word
  depth : d + r.depth ≤ lim.depth

/-- A smaller need is allowed for if a larger one is, also with a larger free pointer and at a
larger depth if the sums are not larger. -/
theorem Need.Ok.mono {r r' : Need} {lim : Limits} {fr fr' d d' : ℕ} (h : r.Ok lim fr d)
    (hw : r'.word ≤ r.word) (hc : fr' + r'.cells ≤ fr + r.cells)
    (hd : d' + r'.depth ≤ d + r.depth) : r'.Ok lim fr' d' :=
  ⟨le_trans (by exact_mod_cast hw) h.word, hc.trans h.cells, h.space, hd.trans h.depth⟩

/-- A need that depends on a size and a bound is polynomially bounded in the two: by
`2^s ((n + 1) (U + 1))^k`. -/
def PolyNeed (need : ℕ → ℕ → Need) : Prop :=
  ∃ s k : ℕ, ∀ n U : ℕ, (need n U).word ≤ polyBound s k [n, U] ∧ (need n U).cells ≤
    polyBound s k [n, U] ∧
    (need n U).depth ≤ polyBound s k [n, U]

/-! ## Specifications of single routines -/

/-- A list below fr stays where it is if nothing below fr changes. -/
theorem Seg.of_kept {μ μ' : ℕ → ℤ} {a fr : ℕ} {l : List ℤ} (h : Seg μ a l) (hk : Kept μ μ' fr)
    (hle : a + l.length ≤ fr) : Seg μ' a l :=
  h.of_sameOn hk fun i hi => show a + i < fr by omega

/-! ## Tasks and solvers -/

/-- A problem with a calling convention. -/
structure Task : Type 1 where
  /-- The instances, as they lie in the memory: sizes, bound, addresses, contents. -/
  Inst : Type
  /-- The size of an instance. -/
  size : Inst → ℕ
  /-- The bound on the absolute values of its numbers that is handed to the solver. -/
  bound : Inst → ℕ
  /-- The arguments of the call, without the free pointer, which comes last. -/
  args : Inst → List ℤ
  /-- The instance is valid, and it lies in the memory below the free pointer. -/
  Pre : Inst → (ℕ → ℤ) → ℕ → Prop
  /-- The result and the final memory are right.  (That the cells below the free pointer are
  otherwise unchanged is part of this.) -/
  Post : Inst → (ℕ → ℤ) → ℕ → ℤ → (ℕ → ℤ) → Prop

/-- **Procedure `p` of the program `P` solves the task** within `T (size) (bound)` steps, whenever
the limits allow for `need (size) (bound)`; and so it does in every program that begins with `P`. -/
def Solves (task : Task) (P : Program) (p : ℕ) (T : ℕ → ℕ → ℕ) (need : ℕ → ℕ → Need) : Prop :=
  ∃ body, P[p]? = some body ∧
    ∀ (R : Program) (lim : Limits) (d : ℕ) (x : task.Inst) (μ : ℕ → ℤ) (fr : ℕ), task.Pre x μ fr →
      (need (task.size x) (task.bound x)).Ok lim fr d →
      Ends lim (P ++ R) d body ⟨frame (task.args x ++ [(fr : ℤ)]), μ⟩
        (T (task.size x) (task.bound x))
        fun σ' => task.Post x μ fr (σ'.loc 0) σ'.mem

/-- A solver stays a solver when procedures are appended to its program. -/
theorem Solves.append {task : Task} {P : Program} {p : ℕ} {T : ℕ → ℕ → ℕ} {need : ℕ → ℕ → Need}
    (h : Solves task P p T need) (R : Program) : Solves task (P ++ R) p T need := by
  obtain ⟨body, hp, hb⟩ := h
  refine ⟨body, getElem?_append_of_eq_some hp R, fun R' lim d x μ fr hpre hok => ?_⟩
  rw [List.append_assoc]
  exact hb (R ++ R') lim d x μ fr hpre hok

/-- **A solver meets the specification that its task prescribes**, in every program that begins with
its program. -/
theorem Solves.meets {task : Task} {P₀ : Program} {p : ℕ} {T₀ : ℕ → ℕ → ℕ} {need : ℕ → ℕ → Need}
    (h : Solves task P₀ p T₀ need) (R : Program) {lim : Limits} {d : ℕ} (x : task.Inst) {μ : ℕ → ℤ}
    (fr : ℕ) (hpre : task.Pre x μ fr) (hok : (need (task.size x) (task.bound x)).Ok lim fr d) :
    Meets lim (P₀ ++ R) p d (task.args x ++ [(fr : ℤ)]) μ (T₀ (task.size x) (task.bound x))
      (task.Post x μ fr) := by
  obtain ⟨body, hp, hb⟩ := h
  exact ⟨body, getElem?_append_of_eq_some hp R, hb R lim d x μ fr hpre hok⟩

/-- "The task is solved in time `T`", for a real-valued `T` whose second argument is an upper bound
on the numbers: some solver with a polynomially bounded need takes at most `T n u` steps on every
instance of size `n ≥ 1` with a bound `1 ≤ U ≤ u`. -/
def SolvedIn (task : Task) (T : ℕ → ℝ → ℝ) : Prop :=
  ∃ (P : Program) (p : ℕ) (Tn : ℕ → ℕ → ℕ) (need : ℕ → ℕ → Need), PolyNeed need ∧
    Solves task P p Tn need ∧
    ∀ (n U : ℕ) (u : ℝ), 1 ≤ n → 1 ≤ U → (U : ℝ) ≤ u → (Tn n U : ℝ) ≤ T n u

/-- A larger bound on the running time is still a bound on the running time. -/
theorem SolvedIn.mono {task : Task} {T T' : ℕ → ℝ → ℝ} (h : SolvedIn task T)
    (hT : ∀ (n : ℕ) (u : ℝ), 1 ≤ n → 1 ≤ u → T n u ≤ T' n u) : SolvedIn task T' := by
  obtain ⟨P, p, Tn, need, h1, h2, h3⟩ := h
  refine ⟨P, p, Tn, need, h1, h2, fun n U u hn hU hu => (h3 n U u hn hU hu).trans (hT n u hn ?_)⟩
  exact le_trans (by exact_mod_cast hU) hu

/-- The largest time `Tn n U` for a bound `U ≤ u`.  A program has a natural number as the bound on
its numbers, and a claim on running times a real number. -/
noncomputable def timeUpTo (Tn : ℕ → ℕ → ℕ) (n : ℕ) (u : ℝ) : ℝ :=
  ((Finset.range (⌊u⌋₊ + 1)).sup (Tn n) : ℕ)

theorem le_timeUpTo (Tn : ℕ → ℕ → ℕ) (n : ℕ) {U : ℕ} {u : ℝ} (hu : (U : ℝ) ≤ u) :
    (Tn n U : ℝ) ≤ timeUpTo Tn n u :=
  Nat.cast_le.2 (Finset.le_sup (f := Tn n)
    (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor hu))))

/-- What bounds the time for every natural number `U ≤ u` bounds `timeUpTo`.  For a negative `u`
there is still `U = 0`. -/
theorem timeUpTo_le {Tn : ℕ → ℕ → ℕ} {n : ℕ} {u B : ℝ}
    (h : ∀ U : ℕ, (U : ℝ) ≤ max u 0 → (Tn n U : ℝ) ≤ B) : timeUpTo Tn n u ≤ B := by
  obtain ⟨U, hU, hsup⟩ := Finset.exists_mem_eq_sup (Finset.range (⌊u⌋₊ + 1))
    ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩ (Tn n)
  rw [timeUpTo, hsup]
  refine h U ((Nat.cast_le.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hU))).trans ?_)
  rcases le_total 0 u with hu | hu
  · exact (Nat.floor_le hu).trans (le_max_left u 0)
  · rw [Nat.floor_of_nonpos hu, Nat.cast_zero]
    exact le_max_right u 0

/-- A solver with a polynomially bounded need solves its task in its own time. -/
theorem Solves.solvedIn {task : Task} {P : Program} {p : ℕ} {Tn : ℕ → ℕ → ℕ} {need : ℕ → ℕ → Need}
    (hs : Solves task P p Tn need) (hp : PolyNeed need) : SolvedIn task (timeUpTo Tn) :=
  ⟨P, p, Tn, need, hp, hs, fun n _ _ _ _ hu => le_timeUpTo Tn n hu⟩

/-! ## Hosts -/

/-- A host from the task `lower` to the task `upper`: from every solver of `lower` it makes a solver
of `upper`, by appending procedures, whose time and need are given functions of those of the solver,
and whose need stays polynomially bounded. -/
def IsHost (lower upper : Task) (time : (ℕ → ℕ → ℕ) → ℕ → ℕ → ℕ)
    (need : (ℕ → ℕ → Need) → ℕ → ℕ → Need) : Prop :=
  (∀ (P : Program) (p : ℕ) (T : ℕ → ℕ → ℕ) (r : ℕ → ℕ → Need), Solves lower P p T r →
    ∃ (R : Program) (p' : ℕ), Solves upper (P ++ R) p' (time T) (need r)) ∧
  ∀ r : ℕ → ℕ → Need, PolyNeed r → PolyNeed (need r)

/-- From a host to a transfer of running times.  What remains is arithmetic: a bound for the host's
time function, given a bound for the solver's. -/
theorem IsHost.solvedIn {lower upper : Task} {time : (ℕ → ℕ → ℕ) → ℕ → ℕ → ℕ}
    {need : (ℕ → ℕ → Need) → ℕ → ℕ → Need} (h : IsHost lower upper time need) {T T' : ℕ → ℝ → ℝ}
    (hs : SolvedIn lower T)
    (hb : ∀ Tn : ℕ → ℕ → ℕ, (∀ (n U : ℕ) (u : ℝ), 1 ≤ n → 1 ≤ U → (U : ℝ) ≤ u → (Tn n U : ℝ) ≤
    T n u) → ∀ (n U : ℕ) (u : ℝ), 1 ≤ n → 1 ≤ U → (U : ℝ) ≤ u → (time Tn n U : ℝ) ≤ T' n u) :
    SolvedIn upper T' := by
  obtain ⟨P, p, Tn, r, hr, hsol, hT⟩ := hs
  obtain ⟨R, p', hsol'⟩ := h.1 P p Tn r hsol
  exact ⟨P ++ R, p', time Tn, need r, h.2 r hr, hsol', hb Tn hT⟩

/-! ## Tasks with a list of parameters -/

/-- A problem with a calling convention and a list of parameters. -/
structure TaskN : Type 1 where
  /-- The instances, as they lie in the memory. -/
  Inst : Type
  /-- The parameters on which time and need depend. -/
  pars : Inst → List ℕ
  /-- The arguments of the call, without the free pointer, which comes last. -/
  args : Inst → List ℤ
  /-- The instance is valid, and it lies in the memory below the free pointer. -/
  Pre : Inst → (ℕ → ℤ) → ℕ → Prop
  /-- The result and the final memory are right. -/
  Post : Inst → (ℕ → ℤ) → ℕ → ℤ → (ℕ → ℤ) → Prop

/-- Procedure `p` of the program `P` solves the task within `T pars` steps, whenever the limits
allow for `need pars`; and so it does in every program that begins with `P`. -/
def SolvesN (task : TaskN) (P : Program) (p : ℕ) (T : List ℕ → ℕ) (need : List ℕ → Need) : Prop :=
  ∃ body, P[p]? = some body ∧
    ∀ (R : Program) (lim : Limits) (d : ℕ) (x : task.Inst) (μ : ℕ → ℤ) (fr : ℕ), task.Pre x μ fr →
      (need (task.pars x)).Ok lim fr d →
      Ends lim (P ++ R) d body ⟨frame (task.args x ++ [(fr : ℤ)]), μ⟩ (T (task.pars x))
        fun σ' => task.Post x μ fr (σ'.loc 0) σ'.mem

/-- A solver stays a solver when procedures are appended to its program. -/
theorem SolvesN.append {task : TaskN} {P : Program} {p : ℕ} {T : List ℕ → ℕ} {need : List ℕ → Need}
    (h : SolvesN task P p T need) (R : Program) : SolvesN task (P ++ R) p T need := by
  obtain ⟨body, hp, hb⟩ := h
  refine ⟨body, getElem?_append_of_eq_some hp R, fun R' lim d x μ fr hpre hok => ?_⟩
  rw [List.append_assoc]
  exact hb (R ++ R') lim d x μ fr hpre hok

/-- A solver meets the specification of its task, at the depth d at which it runs. -/
theorem SolvesN.meets {task : TaskN} {P₀ : Program} {p : ℕ} {T₀ : List ℕ → ℕ}
    {need : List ℕ → Need} (h : SolvesN task P₀ p T₀ need) (R : Program) {lim : Limits} {d : ℕ}
    (x : task.Inst) {μ : ℕ → ℤ} {fr : ℕ} (hpre : task.Pre x μ fr)
    (hok : (need (task.pars x)).Ok lim fr d) :
    Meets lim (P₀ ++ R) p d (task.args x ++ [(fr : ℤ)]) μ (T₀ (task.pars x))
      (task.Post x μ fr) := by
  obtain ⟨body, hp, hb⟩ := h
  exact ⟨body, getElem?_append_of_eq_some hp R, hb R lim d x μ fr hpre hok⟩

/-- A need that is polynomially bounded in the parameters. -/
def PolyNeedN (need : List ℕ → Need) : Prop :=
  ∃ s k : ℕ, ∀ ps : List ℕ, (need ps).word ≤ polyBound s k ps ∧ (need ps).cells ≤ polyBound s k ps ∧
    (need ps).depth ≤ polyBound s k ps

end Light
end

section
/-! unit: Submission.ThreeSum.BandRawAMemory (from Submission/Submission/ThreeSum/BandRawAMemory.lean) -/

/-! # The three retained parallel arrays of A-value incidences -/

namespace ThreeSum.BandRawA

open Light BandCandidateRows

set_option maxHeartbeats 1400000

structure Stored (μ : ℕ → ℤ) (vals owners positions : ℕ)
    (f : ℕ → ℤ) (ls : List Label) : Prop where
  valueRows : Seg μ vals (values f ls)
  ownerRows : Seg μ owners (ownerLabels ls)
  positionRows : Seg μ positions (positionLabels ls)

theorem Stored.empty (μ : ℕ → ℤ) (vals owners positions : ℕ) (f : ℕ → ℤ) :
    Stored μ vals owners positions f [] := ⟨by simp [values],by simp [ownerLabels],by simp [positionLabels]⟩

theorem Stored.append {μ : ℕ → ℤ} {vals owners positions : ℕ} {f : ℕ → ℤ} {as bs : List Label}
    (H : Stored μ vals owners positions f as)
    (K : Stored μ (vals+as.length) (owners+as.length) (positions+as.length) f bs) :
    Stored μ vals owners positions f (as++bs) := by
  constructor
  · rw [values,List.map_append]
    exact seg_append.mpr ⟨H.valueRows,by simpa only [values,List.length_map] using K.valueRows⟩
  · rw [ownerLabels,List.map_append]
    exact seg_append.mpr ⟨H.ownerRows,by simpa only [ownerLabels,List.length_map] using K.ownerRows⟩
  · rw [positionLabels,List.map_append]
    exact seg_append.mpr ⟨H.positionRows,by simpa only [positionLabels,List.length_map] using K.positionRows⟩

theorem row_position_lt {n g owner j : ℕ} {r : Record}
    (hj : j < (row n g owner r).length) : BandPartition.start g r.a+j < n := by
  rw [row_length] at hj
  split_ifs at hj with hf
  · have hh := BandPartition.stop_le n g r.a
    unfold bandLength at hj
    omega
  · omega

theorem row_stored {μ : ℕ → ℤ} {vals owners positions n g owner : ℕ}
    {r : Record} {f : ℕ → ℤ}
    (H : ∀ j < (row n g owner r).length,
      μ (vals+j)=f (BandPartition.start g r.a+j) ∧ μ (owners+j)=(owner : ℤ) ∧
        μ (positions+j)=((BandPartition.start g r.a+j : ℕ) : ℤ)) :
    Stored μ vals owners positions f (row n g owner r) := by
  constructor
  · intro j hj
    have hj' : j < (row n g owner r).length := by simpa only [values_length] using hj
    dsimp only [values] at hj ⊢
    rw [List.getElem_map,row_getElem hj']
    exact (H j hj').1
  · intro j hj
    have hj' : j < (row n g owner r).length := by simpa only [ownerLabels_length] using hj
    dsimp only [ownerLabels] at hj ⊢
    rw [List.getElem_map,row_getElem hj']
    exact (H j hj').2.1
  · intro j hj
    have hj' : j < (row n g owner r).length := by simpa only [positionLabels_length] using hj
    dsimp only [positionLabels] at hj ⊢
    rw [List.getElem_map,row_getElem hj']
    exact (H j hj').2.2

theorem Stored.keep_before_append {μ ν : ℕ → ℤ} {vals owners positions capacity len : ℕ}
    {f : ℕ → ℤ} {ls : List Label}
    (H : Stored μ vals owners positions f ls)
    (hk : LightBandRawARow.KeptOthers μ ν (vals+ls.length) (owners+ls.length)
      (positions+ls.length) len)
    (hvals : vals+capacity ≤ owners) (howners : owners+capacity ≤ positions)
    (hfit : ls.length+len ≤ capacity) : Stored ν vals owners positions f ls := by
  constructor
  · apply H.valueRows.congr
    intro j hj
    have hj' : j < ls.length := by simpa only [values_length] using hj
    exact hk _ ⟨Or.inl (by omega),Or.inl (by omega),Or.inl (by omega)⟩
  · apply H.ownerRows.congr
    intro j hj
    have hj' : j < ls.length := by simpa only [ownerLabels_length] using hj
    exact hk _ ⟨Or.inr (by omega),Or.inl (by omega),Or.inl (by omega)⟩
  · apply H.positionRows.congr
    intro j hj
    have hj' : j < ls.length := by simpa only [positionLabels_length] using hj
    exact hk _ ⟨Or.inr (by omega),Or.inr (by omega),Or.inl (by omega)⟩

theorem Stored.of_kept {μ ν : ℕ → ℤ} {vals owners positions fr : ℕ}
    {f : ℕ → ℤ} {ls : List Label} (H : Stored μ vals owners positions f ls)
    (hk : Kept μ ν fr) (hv : vals+ls.length ≤ fr)
    (ho : owners+ls.length ≤ fr) (hp : positions+ls.length ≤ fr) :
    Stored ν vals owners positions f ls :=
  ⟨H.valueRows.of_kept hk (by simpa only [values_length] using hv),
    H.ownerRows.of_kept hk (by simpa only [ownerLabels_length] using ho),
    H.positionRows.of_kept hk (by simpa only [positionLabels_length] using hp)⟩

end ThreeSum.BandRawA
end


