-- Prove2me | Definitions.hex_d3.hex_96.Def_ThreeSumFull14fix4
-- name    : ThreeSumFull14fix4
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T03:02:30.491048+00:00
-- url     : https://prove2.me/theorems/d396a168-bb12-517a-b830-7eca4383be64
-- title:
--   ThreeSumFull14fix4
-- statement:
--   ThreeSumFull14fix4 is the next chunk in the ThreeSum development, following the published chunk 13fix4b. It contains the same statements and proofs as the staged 14fix4 development importing only the published 13fix4b predecessor.

import Definitions.hex_79.hex_39.Def_ThreeSumFull13fix4b
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.OfFn

set_option autoImplicit false

section
/-! unit: Submission.ThreeSum.LightOriginalOffset (from Submission/Submission/ThreeSum/LightOriginalOffset.lean) -/

/-!
# An actual common offset from two original signed key arrays

The fixed program builds both padded histograms, including reversal, from
the supplied integer keys. It computes its own power-of-two capacity and
chooses the least correlation minimum with the checked fast multiplication.
Repeated keys count separately. No histogram or capacity table is supplied.
-/

namespace ThreeSum.LightOriginalOffset

open Light LightResidues LightResidueHistogram
open KaratsubaInterface CyclicFold
open scoped BigOperators

set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

def selected (p : ℕ) [NeZero p] (left right : ℕ → ℤ) (nLeft nRight : ℕ) : ℕ :=
  LightBalancedOffset.offset (signedHistogram p 1 right nRight)
    (signedHistogram p 1 left nLeft)

theorem selected_lt (p : ℕ) [NeZero p] (left right : ℕ → ℤ) (nLeft nRight : ℕ) :
    selected p left right nLeft nRight < p := LightBalancedOffset.offset_lt ..

/-- The actual selected offset satisfies the exact raw-incidence mean bound,
including duplicate keys in either original array. -/
theorem selected_pairMass_bound (p : ℕ) [NeZero p] (left right : ℕ → ℤ)
    (nLeft nRight : ℕ) :
    p * Histograms.pairMass (Finset.range nLeft) (Finset.range nRight)
      (fun i => (left i : ZMod p)) (fun i => (right i : ZMod p))
      (fun _ => 1) (fun _ => 1) (selected p left right nLeft nRight : ZMod p) ≤
        nLeft*nRight := by
  have h := LightBalancedOffset.offset_balanced (signedHistogram p 1 right nRight)
    (signedHistogram p 1 left nLeft)
  rw [sum_signedHistogram,sum_signedHistogram] at h
  change p * Balancing.correlation _ _ (selected p left right nLeft nRight : ZMod p) ≤ _ at h
  unfold signedHistogram at h
  rw [Histograms.correlation_histograms] at h
  simpa only [one_mul,Nat.mul_comm] using h

/-- Left and right signed key arrays, their lengths, modulus, maximum
length, and first free address. -/
def body (pCapacity pHist pOffset : ℕ) : Stmt :=
  (Stmt.seq (
  .call pCapacity [v 4] 7 ) (Stmt.seq (
  .set 8 ((Expr.op Op.add (v 6 ) ( v 7))) ) (Stmt.seq (
  .set 9 ((Expr.op Op.add (v 6 ) ( (Expr.op Op.mul (k 2 ) ( v 7))))) ) (Stmt.seq (
  .set 10 ((Expr.op Op.add (v 6 ) ( (Expr.op Op.mul (k 3 ) ( v 7))))) ) (Stmt.seq (
  .set 11 ((Expr.op Op.add (v 6 ) ( (Expr.op Op.mul (k 5 ) ( v 7))))) ) (Stmt.seq (
  .set 12 ((Expr.op Op.add (v 11 ) ( v 5))) ) (Stmt.seq (
  .call pHist [v 0,v 9,v 2,v 4,v 7,v 11,v 12,(Expr.op Op.sub (k 0 ) ( k 1))] 13 ) (Stmt.seq (
  .call pHist [v 1,v 8,v 3,v 4,v 7,v 11,v 12,k 1] 13 ) (
  .call pOffset [v 7,v 8,v 9,v 10,v 6,v 12,v 4] 0
)))))))))

def time (p nLeft nRight U : ℕ) : ℕ := LightCapacity.time p+
  LightResidueHistogram.time nLeft (capacity p) U+
  LightResidueHistogram.time nRight (capacity p) U+
  LightBalancedOffset.time (Nat.clog 2 p) p+300
def space (free p N U : ℕ) : ℕ := free+13*capacity p+N+Nat.log 2 (U+1)+2
def word (p N U : ℕ) : ℕ := LightKaratsuba.wordBound (capacity p) N+4*U+4*p+16

structure Procs (P : Program) (pMain : ℕ) where
  pCapacity : ℕ
  pHist : ℕ
  pResidues : ℕ
  pEmod : ℕ
  pHistogram : ℕ
  pFill : ℕ
  pOffset : ℕ
  pCyclic : ℕ
  pMultiply : ℕ
  pHalf : ℕ
  pLinear : ℕ
  pMinimum : ℕ
  capacityProc : P[pCapacity]? = some LightCapacity.body
  histogram : P[pHist]? = some (LightResidueHistogram.body pResidues pHistogram)
  residues : P[pResidues]? = some (residuesBody pEmod)
  emod : P[pEmod]? = some emodBody
  count : P[pHistogram]? = some (LightHistogram.histogramBody pFill)
  offset : P[pOffset]? = some (LightBalancedOffset.body pCyclic pMinimum)
  cyclic : P[pCyclic]? = some (LightCyclic.body pMultiply pLinear)
  karatsuba : LightKaratsuba.Procs P pMultiply pHalf pLinear pFill
  minimum : P[pMinimum]? = some LightMinimum.body
  main : P[pMain]? = some (body pCapacity pHist pOffset)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem Procs.meets {pMain a b nLeft nRight p N free U : ℕ} [NeZero p]
    {μ : ℕ → ℤ} (C : Procs P pMain)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (ha : a+nLeft ≤ free) (hb : b+nRight ≤ free)
    (hnLeft : nLeft ≤ N) (hnRight : nRight ≤ N)
    (hspace : space free p N U ≤ lim.space) (hword : (word p N U : ℤ) ≤ lim.word)
    (hd : d+Nat.clog 2 p+4 ≤ lim.depth)
    (hLeft : ∀ i < nLeft, |μ (a+i)| ≤ (U : ℤ))
    (hRight : ∀ i < nRight, |μ (b+i)| ≤ (U : ℤ)) :
    Meets lim P pMain d [a,b,nLeft,nRight,p,N,free] μ (time p nLeft nRight U)
      (fun r ν => r = (selected p (fun i => μ (a+i)) (fun i => μ (b+i)) nLeft nRight : ℤ) ∧
        Kept μ ν free) := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  let q := capacity p
  have hq : 0 < q := Nat.pow_pos (by decide)
  have hpq : p ≤ q := le_capacity p
  have hspace' : free+13*q+N+Nat.log 2 (U+1)+2 ≤ lim.space := hspace
  have hkw : (LightKaratsuba.wordBound q N : ℤ) ≤ lim.word := by
    exact (Int.ofNat_le.mpr (show LightKaratsuba.wordBound q N ≤ word p N U by
      unfold word; change LightKaratsuba.wordBound (capacity p) N ≤ _; omega)).trans hword
  have hew : (4*U+4*p+16 : ℤ) ≤ lim.word := by
    have hh : 4*U+4*p+16 ≤ word p N U := by unfold word; omega
    exact_mod_cast (Int.ofNat_le.mpr hh).trans hword
  have hcw : ((2*p+1 : ℕ) : ℤ) ≤ lim.word := by push_cast; omega
  let F := signedHistogram p 1 (fun i => μ (b+i)) nRight
  let H := signedHistogram p 1 (fun i => μ (a+i)) nLeft
  have hHneg : signedHistogram p (-1) (fun i => μ (a+i)) nLeft = (fun z => H (-z)) := by
    funext z
    exact signedHistogram_neg p _ _ z
  have hFbound : Karatsuba.CoeffBound (vector p F) (N : ℤ) := by
    have hh := padded_histogram_bound (p := p) 1 (fun i => μ (b+i)) nRight 0
    simp only [padTo,Nat.zero_sub,List.replicate_zero,List.append_nil] at hh
    intro i
    exact (hh i).trans (Int.ofNat_le.mpr hnRight)
  have hHbound : Karatsuba.CoeffBound (vector p (fun z => H (-z))) (N : ℤ) := by
    have hh := padded_histogram_bound (p := p) (-1) (fun i => μ (a+i)) nLeft 0
    simp only [padTo,Nat.zero_sub,List.replicate_zero,List.append_nil] at hh
    rw [hHneg] at hh
    intro i
    exact (hh i).trans (Int.ofNat_le.mpr hnLeft)
  apply Meets.of_body C.main
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((LightCapacity.meets C.capacityProc μ hp hcw) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (LightCapacity.meets C.capacityProc μ hp hcw) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, q, capacity, ]; first | omega | (ring_nf; omega)) | omega | (simp [q, capacity] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, q, capacity] <;> omega)
      on_goal -1 => (rintro capVal μ₀ ⟨hcapacity,hmem⟩; try with_unfolding_none refine Ends.skip ?_))
  subst μ₀
  subst capVal
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (free+q) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (free+2*q) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (free+3*q) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (free+5*q) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (free+5*q+N) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((LightResidueHistogram.meets (d := d+1) (src := a) (dst := free+2*q) (codes := free+5*q) (work := free+5*q+N) (cap := q) (c := -1) C.histogram C.residues C.emod C.count C.karatsuba.fill hw (by omega) hp hpq (by omega) (by omega) (by omega) (by omega) (by norm_num) hew hLeft) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (LightResidueHistogram.meets (d := d+1) (src := a) (dst := free+2*q) (codes := free+5*q) (work := free+5*q+N) (cap := q) (c := -1) C.histogram C.residues C.emod C.count C.karatsuba.fill hw (by omega) hp hpq (by omega) (by omega) (by omega) (by omega) (by norm_num) hew hLeft) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, q, capacity, ]; first | omega | (ring_nf; omega)) | omega | (simp [q, capacity] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, q, capacity] <;> omega)
      on_goal -1 => (rintro _ μ₁ ⟨hLeftSeg,hkeep₁⟩; try with_unfolding_none refine Ends.skip ?_))
  rw [hHneg] at hLeftSeg
  have hRightRead (i : ℕ) (hi : i < nRight) : μ₁ (b+i) = μ (b+i) :=
    hkeep₁ _ ⟨by omega,Or.inl (by omega)⟩
  have hRight₁ : ∀ i < nRight, |μ₁ (b+i)| ≤ (U : ℤ) := by
    intro i hi
    rw [hRightRead i hi]
    exact hRight i hi
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((LightResidueHistogram.meets (d := d+1) (src := b) (dst := free+q) (codes := free+5*q) (work := free+5*q+N) (cap := q) (c := 1) C.histogram C.residues C.emod C.count C.karatsuba.fill hw (by omega) hp hpq (by omega) (by omega) (by omega) (by omega) (by norm_num) hew hRight₁) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (LightResidueHistogram.meets (d := d+1) (src := b) (dst := free+q) (codes := free+5*q) (work := free+5*q+N) (cap := q) (c := 1) C.histogram C.residues C.emod C.count C.karatsuba.fill hw (by omega) hp hpq (by omega) (by omega) (by omega) (by omega) (by norm_num) hew hRight₁) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, q, capacity, ]; first | omega | (ring_nf; omega)) | omega | (simp [q, capacity] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, q, capacity] <;> omega)
      on_goal -1 => (rintro _ μ₂ ⟨hRightSeg,hkeep₂⟩; try with_unfolding_none refine Ends.skip ?_))
  rw [ModuloCounts.signedHistogram_congr (p := p) (c := 1) hRightRead] at hRightSeg
  have hLeftSeg₂ : Seg μ₂ (free+2*q) (padTo q (vector p (fun z => H (-z)))) := by
    intro i hi
    have hlen : (padTo q (vector p (fun z => H (-z)))).length = q :=
      padTo_length _ _ (by rw [vector_length]; exact hpq)
    have hiq : i < q := by omega
    rw [hkeep₂ _ ⟨by omega,Or.inr (by omega)⟩]
    exact hLeftSeg i hi
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((LightBalancedOffset.meets (d := d+1) (k := Nat.clog 2 p) (a := free+q) (b := free+2*q) (prod := free+3*q) (dst := free) (work := free+5*q+N) C.offset C.cyclic C.minimum C.karatsuba F H hw hpq hRightSeg hLeftSeg₂ hFbound hHbound (by change free+q+q ≤ free+5*q+N; omega) (by change free+2*q+q ≤ free+5*q+N; omega) (by change free+3*q+2*q ≤ free+5*q+N; omega) (by omega) (by right; change free+p ≤ free+3*q; omega) (by change free+5*q+N+8*q ≤ lim.space; omega) hkw (by omega)) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (LightBalancedOffset.meets (d := d+1) (k := Nat.clog 2 p) (a := free+q) (b := free+2*q) (prod := free+3*q) (dst := free) (work := free+5*q+N) C.offset C.cyclic C.minimum C.karatsuba F H hw hpq hRightSeg hLeftSeg₂ hFbound hHbound (by change free+q+q ≤ free+5*q+N; omega) (by change free+2*q+q ≤ free+5*q+N; omega) (by change free+3*q+2*q ≤ free+5*q+N; omega) (by omega) (by right; change free+p ≤ free+3*q; omega) (by change free+5*q+N+8*q ≤ lim.space; omega) hkw (by omega)) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, q, capacity, ]; first | omega | (ring_nf; omega)) | omega | (simp [q, capacity] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, q, capacity] <;> omega)
      on_goal -1 => (rintro result μ₃ ⟨hresult,hkeep₃⟩; try with_unfolding_none refine Ends.skip ?_))
  refine ⟨hresult,?_⟩
  intro i hi
  change μ₃ i = μ i
  rw [hkeep₃ i (by omega) (Or.inl (by omega)) (Or.inl (by omega))]
  exact (hkeep₂ i ⟨by omega,Or.inl (by omega)⟩).trans
    (hkeep₁ i ⟨by omega,Or.inl (by omega)⟩)

def program : Program :=
  [body 1 2 7,LightCapacity.body,LightResidueHistogram.body 3 5,residuesBody 4,
    emodBody,LightHistogram.histogramBody 6,fillBody,LightBalancedOffset.body 8 12,
    LightCyclic.body 9 11,LightKaratsuba.body 9 10 11 6,halfBody,
    LightArray.linearBody,LightMinimum.body]

def programProcs : Procs program 0 :=
  ⟨1,2,3,4,5,6,7,8,9,10,11,12,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    ⟨rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

theorem program_length : program.length = 13 := rfl

theorem program_meets {a b nLeft nRight p N free U : ℕ} [NeZero p] {μ : ℕ → ℤ}
    (hw : (lim.space : ℤ) ≤ lim.word)
    (ha : a+nLeft ≤ free) (hb : b+nRight ≤ free)
    (hnLeft : nLeft ≤ N) (hnRight : nRight ≤ N)
    (hspace : space free p N U ≤ lim.space) (hword : (word p N U : ℤ) ≤ lim.word)
    (hd : d+Nat.clog 2 p+4 ≤ lim.depth)
    (hLeft : ∀ i < nLeft, |μ (a+i)| ≤ (U : ℤ))
    (hRight : ∀ i < nRight, |μ (b+i)| ≤ (U : ℤ)) :
    Meets lim program 0 d [a,b,nLeft,nRight,p,N,free] μ (time p nLeft nRight U)
      (fun r ν => r = (selected p (fun i => μ (a+i)) (fun i => μ (b+i)) nLeft nRight : ℤ) ∧
        Kept μ ν free) :=
  programProcs.meets hw ha hb hnLeft hnRight hspace hword hd hLeft hRight

theorem time_bound (p nLeft nRight U : ℕ) :
    time p nLeft nRight U ≤ LightKaratsuba.time (Nat.clog 2 p)+252*capacity p+
      131*(nLeft+nRight)*(Nat.log 2 (U+1)+1)+12*Nat.clog 2 p+642 := by
  have hL := LightResidueHistogram.time_bound nLeft (capacity p) U
  have hR := LightResidueHistogram.time_bound nRight (capacity p) U
  have hM := LightBalancedOffset.time_bound (Nat.clog 2 p) p (le_capacity p)
  change LightBalancedOffset.time (Nat.clog 2 p) p ≤
    LightKaratsuba.time (Nat.clog 2 p)+226*capacity p+226 at hM
  calc
    time p nLeft nRight U ≤ LightCapacity.time p+
        (13*capacity p+131*nLeft*(Nat.log 2 (U+1)+1)+53)+
        (13*capacity p+131*nRight*(Nat.log 2 (U+1)+1)+53)+
        (LightKaratsuba.time (Nat.clog 2 p)+226*capacity p+226)+300 := by
      unfold time
      omega
    _ = _ := by unfold LightCapacity.time; ring

end ThreeSum.LightOriginalOffset
end

section
/-! unit: Submission.ThreeSum.GlobalKeyOffset (from Submission/Submission/ThreeSum/GlobalKeyOffset.lean) -/

/-!
# The actual array-selected offset balances original output records

The program's right histogram is indexed by literal key-array positions.
This module transports that count bijectively to the original global output
type, retaining distinct outputs that happen to have equal integer keys.
-/

namespace ThreeSum.GlobalKeyOffset

open GlobalEncoding GlobalKeyEnumeration
open scoped BigOperators

set_option maxHeartbeats 1800000

noncomputable def recordEquiv (h J : ℕ) : Fin (globalRecords h J).length ≃ GlobalOutput h J :=
  Equiv.ofBijective (globalRecords h J).get
    ⟨(globalRecords_nodup h J).injective_get,fun q => List.mem_iff_get.mp (mem_globalRecords h J q)⟩

theorem keys_length_records (h J : ℕ) : (globalKeys h J).length=(globalRecords h J).length := by
  rw [globalKeys_eq_map,List.length_map]

theorem key_getD_record (h J : ℕ) (i : Fin (globalRecords h J).length) :
    (globalKeys h J).getD i.val 0=globalKey (recordEquiv h J i) := by
  rw [globalKeys_eq_map,List.getD_eq_getElem _ _ (by simpa only [List.length_map] using i.isLt),
    List.getElem_map]
  rfl

/-- Raw left incidences are array positions, even when their values coincide. -/
def wantedCount (p : ℕ) (left : List ℤ) (h J : ℕ) (d : ℤ) : ℕ :=
  ∑ i : Fin left.length, ∑ q : GlobalOutput h J,
    if (globalKey q : ZMod p)-(left.getD i.val 0 : ZMod p)=(d : ZMod p) then 1 else 0

theorem pairMass_eq_wantedCount (p : ℕ) [NeZero p] (left : List ℤ) (h J : ℕ) (d : ℤ) :
    Histograms.pairMass (Finset.range left.length) (Finset.range (globalKeys h J).length)
      (fun i => (left.getD i 0 : ZMod p))
      (fun i => ((globalKeys h J).getD i 0 : ZMod p))
      (fun _ => 1) (fun _ => 1) (d : ZMod p) = wantedCount p left h J d := by
  unfold Histograms.pairMass wantedCount
  rw [keys_length_records,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Fin.sum_univ_eq_sum_range]
  apply Fintype.sum_equiv (recordEquiv h J)
  intro j
  dsimp only
  simp only [key_getD_record,one_mul]

def selected (p : ℕ) [NeZero p] (left : List ℤ) (h J : ℕ) : ℕ :=
  LightOriginalOffset.selected p (fun i => left.getD i 0)
    (fun i => (globalKeys h J).getD i 0) left.length (globalKeys h J).length

theorem selected_lt (p : ℕ) [NeZero p] (left : List ℤ) (h J : ℕ) :
    selected p left h J < p := LightOriginalOffset.selected_lt ..

theorem selected_wanted_bound (p : ℕ) [NeZero p] (left : List ℤ) (h J : ℕ) :
    p*wantedCount p left h J (selected p left h J) ≤
      left.length*(scheduleSize h^J*LocalCoverBounds.outputCount (512*h) h^J) := by
  have hh := LightOriginalOffset.selected_pairMass_bound p
    (fun i => left.getD i 0) (fun i => (globalKeys h J).getD i 0)
    left.length (globalKeys h J).length
  have hmass := pairMass_eq_wantedCount p left h J (selected p left h J)
  simp only [Int.cast_natCast] at hmass
  rw [← hmass]
  simpa only [selected,globalKeys_length] using hh

theorem residue_relation_iff (p : ℕ) (left right d : ℤ) :
    (right : ZMod p)-(left : ZMod p)=(d : ZMod p) ↔ (p : ℤ) ∣ left+d-right := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_add,sub_eq_zero]
  constructor
  · intro hh
    simpa only [add_comm] using (sub_eq_iff_eq_add.mp hh).symm
  · intro hh
    apply sub_eq_iff_eq_add.mpr
    simpa only [add_comm] using hh.symm

theorem wantedCount_eq_divisibility (p : ℕ) (left : List ℤ) (h J : ℕ) (d : ℤ) :
    wantedCount p left h J d =
      ∑ i : Fin left.length, ∑ q : GlobalOutput h J,
        if (p : ℤ) ∣ left.getD i.val 0+d-globalKey q then 1 else 0 := by
  simp only [wantedCount,residue_relation_iff]

end ThreeSum.GlobalKeyOffset
end

section
/-! unit: Submission.ThreeSum.RawAKeyLists (from Submission/Submission/ThreeSum/RawAKeyLists.lean) -/

/-!
# Original A positions and all three guarded lifts

The physical key order is lift-major, preserving every original position.
The selected-offset count is transported to the unchanged guarded wanted
labels used by raw reporting, including repeated input values.
-/

namespace ThreeSum.RawAKeyLists

open GlobalEncoding RawIncidences GlobalKeyEnumeration LocalHashMoments LocalCoverBounds
open scoped BigOperators

set_option maxHeartbeats 900000

abbrev Record (xs : List ℤ) := Fin 3 × Fin xs.length

def records (xs : List ℤ) : List (Record xs) :=
  (List.finRange 3).product (List.finRange xs.length)

def key (P : ℤ) (xs : List ℤ) (r : Record xs) : ℤ :=
  xs.getD r.2.val 0 % P+lift r.1*P

def keys (P : ℤ) (xs : List ℤ) : List ℤ := (records xs).map (key P xs)

theorem records_length (xs : List ℤ) : (records xs).length=3*xs.length := by
  calc
    _ = (List.finRange 3).length*(List.finRange xs.length).length := List.length_product _ _
    _ = _ := by rw [List.length_finRange,List.length_finRange]

theorem records_nodup (xs : List ℤ) : (records xs).Nodup :=
  (List.nodup_finRange 3).product (List.nodup_finRange xs.length)

theorem mem_records (xs : List ℤ) (r : Record xs) : r ∈ records xs := by
  exact List.mem_product.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩

theorem keys_length (P : ℤ) (xs : List ℤ) : (keys P xs).length=3*xs.length := by
  rw [keys,List.length_map,records_length]

theorem keys_length_records (P : ℤ) (xs : List ℤ) :
    (keys P xs).length=(records xs).length := List.length_map ..

noncomputable def recordEquiv (xs : List ℤ) : Fin (records xs).length ≃ Record xs :=
  Equiv.ofBijective (records xs).get
    ⟨(records_nodup xs).injective_get,fun r => List.mem_iff_get.mp (mem_records xs r)⟩

theorem key_getD_record (P : ℤ) (xs : List ℤ) (i : Fin (records xs).length) :
    (keys P xs).getD i.val 0=key P xs (recordEquiv xs i) := by
  rw [keys,List.getD_eq_getElem _ _ (by simpa only [List.length_map] using i.isLt),
    List.getElem_map]
  rfl

theorem keys_eq_liftRows (P : ℤ) (xs : List ℤ) :
    keys P xs=(List.finRange 3).flatMap
      (fun j => xs.map (fun x => x%P+lift j*P)) := by
  unfold keys records
  simp only [List.product,List.map_flatMap,List.map_map,Function.comp_def]
  congr 1
  funext j
  calc
    _ = ((List.finRange xs.length).map xs.get).map (fun x => x%P+lift j*P) := by
      rw [List.map_map]
      congr 1
      funext i
      simp only [key,List.getD_eq_getElem _ _ i.isLt,List.get_eq_getElem,Function.comp_def]
    _ = _ := by rw [List.map_get_finRange]

theorem key_bounded {P : ℤ} (hP : 0 < P) (xs : List ℤ) (r : Record xs) :
    |key P xs r| ≤ 2*P := by
  have hn := Int.emod_nonneg (xs.getD r.2.val 0) hP.ne'
  have hu := Int.emod_lt_of_pos (xs.getD r.2.val 0) hP
  have hl : -1 ≤ lift r.1 ∧ lift r.1 ≤ 1 := by
    rcases lift_small r.1 with hh | hh | hh <;> rw [hh] <;> norm_num
  unfold key
  apply abs_le.mpr
  constructor <;> nlinarith

theorem keys_bounded {P : ℤ} (hP : 0 < P) (xs : List ℤ) :
    ∀ x ∈ keys P xs, |x| ≤ 2*P := by
  intro x hx
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hx
  exact key_bounded hP xs r

theorem sum_keys_eq (P : ℤ) (xs : List ℤ) (f : ℤ → ℕ) :
    (∑ i : Fin (keys P xs).length, f ((keys P xs).getD i.val 0))=
      ∑ i : Fin xs.length, ∑ j : Fin 3, f (xs.getD i.val 0%P+lift j*P) := by
  rw [keys_length_records]
  calc
    _ = ∑ r : Record xs, f (key P xs r) := by
      apply Fintype.sum_equiv (recordEquiv xs)
      intro i
      rw [key_getD_record]
    _ = _ := by rw [Fintype.sum_prod_type,Finset.sum_comm]; rfl

def guardedCount (M : ℕ) (P : ℤ) (xs : List ℤ) (h J : ℕ) (d : ℤ) : ℕ :=
  ∑ i : Fin xs.length, ∑ j : Fin 3, ∑ q : GlobalOutput h J,
    if (M : ℤ) ∣ xs.getD i.val 0%P+lift j*P+d-globalKey q then 1 else 0

theorem wantedCount_eq_guardedCount (M : ℕ) (P : ℤ) (xs : List ℤ) (h J : ℕ) (d : ℤ) :
    GlobalKeyOffset.wantedCount M (keys P xs) h J d=guardedCount M P xs h J d := by
  rw [GlobalKeyOffset.wantedCount_eq_divisibility]
  simpa only [guardedCount] using sum_keys_eq P xs
    (fun x => ∑ q : GlobalOutput h J, if (M : ℤ) ∣ x+d-globalKey q then 1 else 0)

def selected (M : ℕ) [NeZero M] (P : ℤ) (xs : List ℤ) (h J : ℕ) : ℕ :=
  GlobalKeyOffset.selected M (keys P xs) h J

theorem selected_lt (M : ℕ) [NeZero M] (P : ℤ) (xs : List ℤ) (h J : ℕ) :
    selected M P xs h J < M := GlobalKeyOffset.selected_lt ..

theorem selected_guarded_bound (M : ℕ) [NeZero M] (P : ℤ) (xs : List ℤ) (h J : ℕ) :
    M*guardedCount M P xs h J (selected M P xs h J) ≤
      3*xs.length*(scheduleSize h^J*LocalCoverBounds.outputCount (512*h) h^J) := by
  have hh := GlobalKeyOffset.selected_wanted_bound M (keys P xs) h J
  simpa only [wantedCount_eq_guardedCount,keys_length,selected] using hh

def wanted (M : ℕ) (P : ℤ) (xs : List ℤ) (h J : ℕ) (d : ℤ) :
    Finset (RawReporting.Wanted h J (Fin xs.length)) :=
  Finset.univ.filter fun w =>
    (M : ℤ) ∣ xs.getD w.1.val 0%P+lift w.2.1*P+d-globalKey w.2.2

theorem mem_wanted {M h J : ℕ} {P d : ℤ} {xs : List ℤ}
    {w : RawReporting.Wanted h J (Fin xs.length)} :
    w ∈ wanted M P xs h J d ↔
      (M : ℤ) ∣ xs.getD w.1.val 0%P+lift w.2.1*P+d-globalKey w.2.2 := by
  simp only [wanted,Finset.mem_filter,Finset.mem_univ,true_and]

theorem wanted_card (M : ℕ) (P : ℤ) (xs : List ℤ) (h J : ℕ) (d : ℤ) :
    (wanted M P xs h J d).card=guardedCount M P xs h J d := by
  rw [wanted,Finset.card_eq_sum_ones,Finset.sum_filter,Fintype.sum_prod_type]
  unfold guardedCount
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type]

theorem raw_wanted_mem {h J : ℕ} {P d : ℤ} {xs : List ℤ}
    {β γ : Type*} [Fintype β] [Fintype γ] [DecidableEq β] [DecidableEq γ]
    {T : Finset (Original (Fin xs.length) β γ)} {b : β → ℤ} {c : γ → ℤ}
    {r : RawItem h J (Fin xs.length) β γ}
    (hr : r ∈ rawOn h J P d T (fun i => xs.getD i.val 0) b c) :
    RawReporting.wantedOf r ∈ wanted (localPrime h^J) P xs h J d := by
  apply mem_wanted.mpr
  have hh := (mem_witnesses.mp (mem_rawOn.mp hr).2).2
  simpa only [globalModulus,Nat.cast_pow,RawReporting.wantedOf,tupleKey] using hh

end ThreeSum.RawAKeyLists
end

section
/-! unit: Submission.ThreeSum.LightRawAKeys (from Submission/Submission/ThreeSum/LightRawAKeys.lean) -/

/-!
# Actual construction of the three lifted original A-key arrays

The middle row is computed by the checked signed remainder routine. Two
affine scans append the minus and plus lifts. Every original position is
retained in each row, and the resulting segment is the exact guarded-key
list whose balancing bound is proved in `RawAKeyLists`.
-/

namespace ThreeSum.LightRawAKeys

open Light LightResidues RawIncidences RawAKeyLists

set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

/-- Original array, length, modulus, and first free address. -/
def body (pResidues pAffine : ℕ) : Stmt :=
  (Stmt.seq (
  .set 4 ((Expr.op Op.add (v 3 ) ( (Expr.op Op.mul (k 3 ) ( v 1))))) ) (Stmt.seq (
  .call pResidues [v 0,(Expr.op Op.add (v 3 ) ( v 1)),v 1,v 2,v 4,k 1] 5 ) (Stmt.seq (
  .call pAffine [(Expr.op Op.add (v 3 ) ( v 1)),v 3,v 1,(Expr.op Op.sub (k 0 ) ( v 2)),k 1] 5 ) (Stmt.seq (
  .call pAffine [(Expr.op Op.add (v 3 ) ( v 1)),(Expr.op Op.add (v 3 ) ( (Expr.op Op.mul (k 2 ) ( v 1)))),v 1,v 2,k 1] 5 ) (
  .set 0 (v 3)
)))))

def time (n U : ℕ) : ℕ := residuesTime n U+2*LightReportingAffine.time n+150
def space (free n U : ℕ) : ℕ := free+3*n+Nat.log 2 (U+1)+2
def word (p U : ℕ) : ℕ := 4*U+4*p+16

variable {lim : Limits} {P : Program} {d : ℕ}

theorem meets {pMain pResidues pAffine pEmod src free p U : ℕ} {μ : ℕ → ℤ}
    (hmain : P[pMain]? = some (body pResidues pAffine))
    (hres : P[pResidues]? = some (residuesBody pEmod))
    (haff : P[pAffine]? = some LightReportingAffine.body)
    (hem : P[pEmod]? = some emodBody) (xs : List ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hp : 0 < p)
    (hsrc : src+xs.length ≤ free)
    (hspace : space free xs.length U ≤ lim.space)
    (hword : (word p U : ℤ) ≤ lim.word) (hd : d+2 ≤ lim.depth)
    (hread : Seg μ src xs) (hvalues : ∀ x ∈ xs, |x| ≤ (U : ℤ)) :
    Meets lim P pMain d [src,xs.length,p,free] μ (time xs.length U)
      (fun r ν => r=(free : ℤ) ∧ Seg ν free (keys p xs) ∧ Kept μ ν free) := by
  let n := xs.length
  let work := free+3*n
  have hs : free+3*n+Nat.log 2 (U+1)+2 ≤ lim.space := hspace
  have hew : (4*U+4*p+16 : ℤ) ≤ lim.word := by
    simpa only [word,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using hword
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp
  have hpw : 2*(p : ℤ) ≤ lim.word := by omega
  have horiginal (i : ℕ) (hi : i < n) : μ (src+i)=xs.getD i 0 := by
    rw [List.getD_eq_getElem _ _ hi]
    exact hread i hi
  have hremNonneg (i : ℕ) : (0 : ℤ) ≤ xs.getD i 0%(p : ℤ) :=
    Int.emod_nonneg _ hpz.ne'
  have hremLt (i : ℕ) : xs.getD i 0%(p : ℤ) < (p : ℤ) :=
    Int.emod_lt_of_pos _ hpz
  apply Meets.of_body hmain
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (work : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, work, n, LightReportingAffine.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [work, n, LightReportingAffine.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, work, n, LightReportingAffine.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  have hr := residues_meets (d := d+1) (μ := μ) (src := src) (dst := free+n)
    (work := work) (n := n) (p := p) (U := U) (c := 1) hres hem hw (by omega) hp
    (by dsimp [work]; omega) (by dsimp [work]; omega) (by dsimp [work]; omega)
    (by left; omega) (by norm_num) hew
    (fun i hi => by rw [horiginal i hi,List.getD_eq_getElem _ _ hi]; exact hvalues _ (List.getElem_mem hi))
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hr _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hr ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, n, LightReportingAffine.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [n, LightReportingAffine.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, n, LightReportingAffine.time] <;> omega)
      on_goal -1 => (rintro vr μ₁ ⟨hresValues,hkeep₁⟩; try with_unfolding_none refine Ends.skip ?_))
  have hmid (i : ℕ) (hi : i < n) : μ₁ (free+n+i)=xs.getD i 0%(p : ℤ) := by
    rw [hresValues i hi,residue_cast hp,one_mul,horiginal i hi]
  have hl := LightReportingAffine.meets (d := d+1) (μ := μ₁) (src := free+n) (dst := free)
    (n := n) (b := -(p : ℤ)) (c := 1) haff hw (by omega) (by omega)
    (by right; right; omega)
    (fun i hi => by rw [one_mul,hmid i hi,abs_of_nonneg (hremNonneg i)]; have hh := hremLt i; omega)
    (fun i hi => by rw [one_mul,hmid i hi]; apply abs_le.mpr; have h0 := hremNonneg i; have h1 := hremLt i; constructor <;> omega)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hl _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hl ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, n, LightReportingAffine.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [n, LightReportingAffine.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, n, LightReportingAffine.time] <;> omega)
      on_goal -1 => (rintro vl μ₂ ⟨hleft,hkeep₂⟩; try with_unfolding_none refine Ends.skip ?_))
  have hmid₂ (i : ℕ) (hi : i < n) : μ₂ (free+n+i)=xs.getD i 0%(p : ℤ) := by
    rw [hkeep₂ _ (Or.inr (by omega)),hmid i hi]
  have hr := LightReportingAffine.meets (d := d+1) (μ := μ₂) (src := free+n) (dst := free+2*n)
    (n := n) (b := (p : ℤ)) (c := 1) haff hw (by omega) (by omega)
    (by right; left; omega)
    (fun i hi => by rw [one_mul,hmid₂ i hi,abs_of_nonneg (hremNonneg i)]; have hh := hremLt i; omega)
    (fun i hi => by rw [one_mul,hmid₂ i hi]; apply abs_le.mpr; have h0 := hremNonneg i; have h1 := hremLt i; constructor <;> omega)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hr _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hr ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, n, LightReportingAffine.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [n, LightReportingAffine.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, n, LightReportingAffine.time] <;> omega)
      on_goal -1 => (rintro vp μ₃ ⟨hright,hkeep₃⟩; try with_unfolding_none refine Ends.skip ?_))
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (free : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, n, LightReportingAffine.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [n, LightReportingAffine.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, n, LightReportingAffine.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine ⟨rfl,?_,?_⟩
  · rw [keys_eq_liftRows]
    apply LocalKeyArraySemantics.seg_flatMap_rows _ _ n free
      (fun j hj => by simp only [List.length_map]; rfl)
    intro j hj i hi
    have hj3 : j < 3 := by simpa only [List.length_finRange] using hj
    rw [List.getElem_map]
    have hget : xs[i]=xs.getD i 0 := (List.getD_eq_getElem _ _ hi).symm
    have hcases : j=0 ∨ j=1 ∨ j=2 := by omega
    rcases hcases with rfl | rfl | rfl
    · simp only [Nat.zero_mul,Nat.add_zero]
      change μ₃ (free+i)=xs[i]%(p : ℤ)+lift (0 : Fin 3)*(p : ℤ)
      rw [hget,show lift (0 : Fin 3) = -1 from rfl,neg_one_mul]
      rw [hkeep₃ _ (Or.inl (by omega)),hleft i hi,one_mul,hmid i hi]
      omega
    · simp only [Nat.one_mul]
      change μ₃ (free+n+i)=xs[i]%(p : ℤ)+lift (1 : Fin 3)*(p : ℤ)
      rw [hget,show lift (1 : Fin 3) = 0 from rfl,zero_mul,add_zero]
      rw [hkeep₃ _ (Or.inl (by omega)),hmid₂ i hi]
    · change μ₃ (free+2*n+i)=xs[i]%(p : ℤ)+lift (2 : Fin 3)*(p : ℤ)
      rw [hget,show lift (2 : Fin 3) = 1 from rfl,one_mul,hright i hi,one_mul,hmid₂ i hi]
      omega
  · intro a ha
    change μ₃ a=μ a
    rw [hkeep₃ _ (Or.inl (by omega)),hkeep₂ _ (Or.inl ha),
      hkeep₁ _ ⟨by dsimp [work]; omega,Or.inl (by omega)⟩]

def program : Program := [body 1 2,residuesBody 3,LightReportingAffine.body,emodBody]

theorem program_meets {src free p U : ℕ} {μ : ℕ → ℤ} (xs : List ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hp : 0 < p)
    (hsrc : src+xs.length ≤ free)
    (hspace : space free xs.length U ≤ lim.space)
    (hword : (word p U : ℤ) ≤ lim.word) (hd : d+2 ≤ lim.depth)
    (hread : Seg μ src xs) (hvalues : ∀ x ∈ xs, |x| ≤ (U : ℤ)) :
    Meets lim program 0 d [src,xs.length,p,free] μ (time xs.length U)
      (fun r ν => r=(free : ℤ) ∧ Seg ν free (keys p xs) ∧ Kept μ ν free) :=
  meets rfl rfl rfl rfl xs hw hp hsrc hspace hword hd hread hvalues

theorem time_bound (n U : ℕ) : time n U ≤ 220*(n+1)*(Nat.log 2 (U+1)+1) := by
  unfold time residuesTime residueBudget LightReportingAffine.time
  nlinarith

end ThreeSum.LightRawAKeys
end

section
/-! unit: Submission.ThreeSum.LightWantedRow (from Submission/Submission/ThreeSum/LightWantedRow.lean) -/

/-!
# Append an entire matching residue fiber as original-position pairs

The row performs exactly one iteration per matching right index. It writes
interleaved original left/right positions and preserves every earlier row.
-/

namespace ThreeSum.LightWantedRow

open Light

set_option maxHeartbeats 900000

/-- Left position, right-index array, fiber start/length, output base,
and number of pairs already written. -/
def body : Stmt :=
  .for 6 (v 3) (
    (Stmt.seq (
    .store ((Expr.op Op.add (v 4 ) ( (Expr.op Op.mul (k 2 ) ( ((Expr.op Op.add (v 5 ) ( v 6)))))))) (v 0) ) (
    .store ((Expr.op Op.add (Expr.op Op.add (v 4 ) ( (Expr.op Op.mul (k 2 ) ( ((Expr.op Op.add (v 5 ) ( v 6))))) )) ( k 1))) (M ((Expr.op Op.add (Expr.op Op.add (v 1 ) ( v 2 )) ( v 6)))))))

def time (n : ℕ) : ℕ := 120*n+20

def Inv (μ : ℕ → ℤ) (left src start n dst previous j : ℕ) (σ : State) : Prop :=
  ∃ ν : ℕ → ℤ, σ=⟨frame [left,src,start,n,dst,previous,j],ν⟩ ∧
    (∀ t < j, ν (dst+2*(previous+t))=(left : ℤ) ∧
      ν (dst+2*(previous+t)+1)=μ (src+start+t)) ∧
    SameOutside μ ν (dst+2*previous) (2*n)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem meets {pMain left src start n dst previous : ℕ} {μ : ℕ → ℤ}
    (hmain : P[pMain]? = some body)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hsrc : src+start+n ≤ dst) (hspace : dst+2*(previous+n) ≤ lim.space)
    (hleft : (left : ℤ) ≤ lim.word)
    (hvalues : ∀ t < n, |μ (src+start+t)| ≤ lim.word) :
    Meets lim P pMain d [left,src,start,n,dst,previous] μ (time n)
      (fun _ ν => (∀ t < n, ν (dst+2*(previous+t))=(left : ℤ) ∧
        ν (dst+2*(previous+t)+1)=μ (src+start+t)) ∧
        SameOutside μ ν (dst+2*previous) (2*n)) := by
  apply Meets.of_body hmain
  unfold body time
  refine Ends.for (Inv μ left src start n dst previous) n 112 ?start ?round ?done ?bound
  case start =>
    refine ⟨μ,by simp [update_frame_setLocal],?_,SameOutside.refl⟩
    intro t ht
    omega
  case round =>
    rintro j _ hj _ ⟨ν,rfl,written,kept⟩
    have hread : ν (src+start+j)=μ (src+start+j) := kept _ (Or.inl (by omega))
    have hvalue := abs_le.mp (hvalues j hj)
    have hreadAfter : Function.update ν (dst+2*(previous+j)) (left : ℤ) (src+start+j)=
        μ (src+start+j) := by
      rw [Function.update_of_ne (by omega),hread]
    have haddress : ((src : ℤ)+(start : ℤ)+(j : ℤ)).toNat=src+start+j := by omega
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (dst+2*(previous+j)) (left : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (dst+2*(previous+j)+1) (μ (src+start+j) : ℤ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, haddress, hreadAfter, ]; first | omega | (ring_nf; omega)) | omega | (simp [haddress, hreadAfter] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, haddress, hreadAfter] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨by simp,
      Function.update (Function.update ν (dst+2*(previous+j)) (left : ℤ))
        (dst+2*(previous+j)+1) (μ (src+start+j)),
      by simp [update_frame_setLocal],?_,?_⟩
    · intro t ht
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
      · constructor
        · rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
          exact (written t ht).1
        · rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
          exact (written t ht).2
      · constructor
        · rw [Function.update_of_ne (by omega),Function.update_self]
        · rw [Function.update_self]
    · intro a ha
      rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
      exact kept a ha
  case done =>
    rintro _ _ ⟨ν,rfl,written,kept⟩
    exact ⟨written,kept⟩
  case bound =>
    rintro j _ hj _ ⟨ν,rfl,_,_⟩
    simp

def program : Program := [body]

end ThreeSum.LightWantedRow
end

section
/-! unit: Submission.ThreeSum.SourceBuckets (from Submission/Submission/ThreeSum/SourceBuckets.lean) -/

/-!
# Exact positions of original indices in retained residue buckets

Counting-sort positions preserve every input incidence. The resulting fiber
segments contain no repeated physical indices even when input values agree.
All inverse-enumeration reasoning is semantic; the actual scatter program
writes these positions using a cursor and never searches an input band.
-/

namespace ThreeSum.SourceBuckets

open Finset LightHistogram

set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

def offset (key : ℕ → ℕ) (N r : ℕ) : ℕ := ∑ s ∈ range r, count key s N

@[simp] theorem offset_zero (key : ℕ → ℕ) (N : ℕ) : offset key N 0 = 0 := by
  simp [offset]

theorem offset_succ (key : ℕ → ℕ) (N r : ℕ) :
    offset key N (r+1) = offset key N r+count key r N := by
  exact Finset.sum_range_succ _ _

theorem offset_mono (key : ℕ → ℕ) (N : ℕ) : Monotone (offset key N) := by
  intro r s hrs
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hrs)

theorem count_mono (key : ℕ → ℕ) (r : ℕ) : Monotone (count key r) := by
  intro i j hij
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hij))

theorem count_strict {key : ℕ → ℕ} {r i j : ℕ} (hij : i < j) (hkey : key i = r) :
    count key r i < count key r j := by
  have he := count_succ key r i
  simp only [hkey,ite_true] at he
  have hm := count_mono key r (show i+1 ≤ j by omega)
  omega

theorem offset_total {key : ℕ → ℕ} {N M : ℕ} (hkey : ∀ i < N, key i < M) :
    offset key N M = N := by
  unfold offset count
  have he := Finset.card_eq_sum_card_fiberwise
    (f := key) (s := range N) (t := range M)
    (fun i hi => Finset.mem_range.mpr (hkey i (Finset.mem_range.mp hi)))
  simpa only [Finset.card_range] using he.symm

theorem offset_le {key : ℕ → ℕ} {N M r : ℕ} (hkey : ∀ i < N, key i < M) (hr : r ≤ M) :
    offset key N r ≤ N := by
  exact (offset_mono key N hr).trans_eq (offset_total hkey)

def position (key : ℕ → ℕ) (N i : ℕ) : ℕ := offset key N (key i)+count key (key i) i

theorem position_start (key : ℕ → ℕ) (N i : ℕ) :
    offset key N (key i) ≤ position key N i := Nat.le_add_right _ _

theorem position_end {key : ℕ → ℕ} {N i : ℕ} (hi : i < N) :
    position key N i < offset key N (key i+1) := by
  rw [offset_succ]
  exact Nat.add_lt_add_left (count_strict hi rfl) _

theorem position_lt {key : ℕ → ℕ} {N M i : ℕ} (hkey : ∀ i < N, key i < M) (hi : i < N) :
    position key N i < N :=
  (position_end hi).trans_le (offset_le hkey (by have hk := hkey i hi; omega))

theorem position_lt_of_key_lt {key : ℕ → ℕ} {N i j : ℕ}
    (hi : i < N) (hij : key i < key j) : position key N i < position key N j :=
  (position_end hi).trans_le ((offset_mono key N (by omega)).trans (position_start key N j))

theorem position_injective {key : ℕ → ℕ} {N i j : ℕ}
    (hi : i < N) (hj : j < N) (he : position key N i = position key N j) : i = j := by
  have hk : key i = key j := by
    rcases lt_trichotomy (key i) (key j) with h | h | h
    · have hh := position_lt_of_key_lt hi h
      omega
    · exact h
    · have hh := position_lt_of_key_lt hj h
      omega
  unfold position at he
  rw [hk] at he
  have hcount : count key (key j) i = count key (key j) j := by omega
  rcases lt_trichotomy i j with h | h | h
  · have hh := count_strict h hk
    omega
  · exact h
  · have hh := count_strict (r := key j) h rfl
    omega

theorem position_bucket_iff {key : ℕ → ℕ} {N i r : ℕ} (hi : i < N) :
    offset key N r ≤ position key N i ∧ position key N i < offset key N (r+1) ↔ key i = r := by
  constructor
  · rintro ⟨ha,hb⟩
    rcases lt_trichotomy (key i) r with h | h | h
    · have he := (position_end hi).trans_le (offset_mono key N (show key i+1 ≤ r by omega))
      omega
    · exact h
    · have he := (offset_mono key N (show r+1 ≤ key i by omega)).trans (position_start key N i)
      omega
  · intro he
    have ha := position_start key N i
    have hb := position_end (key := key) hi
    simpa only [he] using And.intro ha hb

theorem exists_position {key : ℕ → ℕ} {N M : ℕ} (hkey : ∀ i < N, key i < M)
    {t : ℕ} (ht : t < N) : ∃ i < N, position key N i = t := by
  let f : Fin N → Fin N := fun i => ⟨position key N i.val,position_lt hkey i.isLt⟩
  have hf : Function.Injective f := by
    intro i j he
    exact Fin.ext (position_injective i.isLt j.isLt (congrArg Fin.val he))
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective hf ⟨t,ht⟩
  exact ⟨i.val,i.isLt,congrArg Fin.val hi⟩

theorem exists_bucket_position {key : ℕ → ℕ} {N M r t : ℕ}
    (hkey : ∀ i < N, key i < M) (hr : r < M) (ht : t < count key r N) :
    ∃ i < N, key i = r ∧ position key N i = offset key N r+t := by
  have htN : offset key N r+t < N := by
    have he := offset_le hkey (show r+1 ≤ M by omega)
    rw [offset_succ] at he
    omega
  obtain ⟨i,hi,he⟩ := exists_position hkey htN
  refine ⟨i,hi,?_,he⟩
  apply (position_bucket_iff hi).mp
  rw [he,offset_succ]
  omega

/-- Concrete array contract produced by prefix offsets and cursor scatter. -/
structure Stored (μ : ℕ → ℤ) (key : ℕ → ℕ) (N M offsets flat : ℕ) : Prop where
  offsets : ∀ r ≤ M, μ (offsets+r) = (offset key N r : ℤ)
  indices : ∀ i < N, μ (flat+position key N i) = (i : ℤ)

def bucketList (μ : ℕ → ℤ) (flat start length : ℕ) : List ℕ :=
  List.ofFn (fun t : Fin length => (μ (flat+start+t.val)).toNat)

theorem bucketList_length (μ : ℕ → ℤ) (flat start length : ℕ) :
    (bucketList μ flat start length).length = length := by simp [bucketList]

theorem Stored.read_bucket {μ : ℕ → ℤ} {key : ℕ → ℕ} {N M offsets flat r t : ℕ}
    (H : Stored μ key N M offsets flat) (hkey : ∀ i < N, key i < M)
    (hr : r < M) (ht : t < count key r N) :
    ∃ i < N, key i = r ∧ position key N i = offset key N r+t ∧
      μ (flat+offset key N r+t) = (i : ℤ) := by
  obtain ⟨i,hi,hki,hpos⟩ := exists_bucket_position hkey hr ht
  refine ⟨i,hi,hki,hpos,?_⟩
  simpa only [hpos,Nat.add_assoc] using H.indices i hi

theorem Stored.mem_bucketList {μ : ℕ → ℤ} {key : ℕ → ℕ} {N M offsets flat r i : ℕ}
    (H : Stored μ key N M offsets flat) (hkey : ∀ i < N, key i < M) (hr : r < M) :
    i ∈ bucketList μ flat (offset key N r) (count key r N) ↔ i < N ∧ key i = r := by
  simp only [bucketList,List.mem_ofFn]
  constructor
  · rintro ⟨t,he⟩
    obtain ⟨j,hj,hkj,_,hread⟩ := H.read_bucket hkey hr t.isLt
    rw [hread,Int.toNat_natCast] at he
    subst i
    exact ⟨hj,hkj⟩
  · rintro ⟨hi,hki⟩
    have ht : count key r i < count key r N := count_strict hi hki
    refine ⟨⟨count key r i,ht⟩,?_⟩
    have he := H.indices i hi
    unfold position at he
    rw [hki] at he
    simpa only [Nat.add_assoc,Int.toNat_natCast] using congrArg Int.toNat he

theorem Stored.nodup_bucketList {μ : ℕ → ℤ} {key : ℕ → ℕ} {N M offsets flat r : ℕ}
    (H : Stored μ key N M offsets flat) (hkey : ∀ i < N, key i < M) (hr : r < M) :
    (bucketList μ flat (offset key N r) (count key r N)).Nodup := by
  apply List.nodup_ofFn.mpr
  intro s t he
  obtain ⟨i,hi,hki,hpi,hri⟩ := H.read_bucket hkey hr s.isLt
  obtain ⟨j,hj,hkj,hpj,hrj⟩ := H.read_bucket hkey hr t.isLt
  dsimp only at he
  rw [hri,hrj,Int.toNat_natCast,Int.toNat_natCast] at he
  subst j
  apply Fin.ext
  omega

theorem Stored.offsets_end {μ : ℕ → ℤ} {key : ℕ → ℕ} {N M offsets flat : ℕ}
    (H : Stored μ key N M offsets flat) (hkey : ∀ i < N, key i < M) :
    μ offsets = 0 ∧ μ (offsets+M) = (N : ℤ) := by
  constructor
  · simpa only [Nat.add_zero,offset_zero,Nat.cast_zero] using H.offsets 0 (by omega)
  · simpa only [offset_total hkey] using H.offsets M le_rfl

end ThreeSum.SourceBuckets
end

section
/-! unit: Submission.ThreeSum.SourceBucketView (from Submission/Submission/ThreeSum/SourceBucketView.lean) -/

/-! # Header-driven exact views of the retained original-index buckets -/

namespace ThreeSum.SourceBucketView

open SourceBuckets LightHistogram

def start (μ : ℕ → ℤ) (offsets r : ℕ) : ℕ := (μ (offsets+r)).toNat
def stop (μ : ℕ → ℤ) (offsets r : ℕ) : ℕ := (μ (offsets+r+1)).toNat
def length (μ : ℕ → ℤ) (offsets r : ℕ) : ℕ := stop μ offsets r-start μ offsets r
def indices (μ : ℕ → ℤ) (offsets flat r : ℕ) : List ℕ :=
  bucketList μ flat (start μ offsets r) (length μ offsets r)

theorem start_eq {μ : ℕ → ℤ} {key : ℕ → ℕ} {N M offsets flat r : ℕ}
    (H : Stored μ key N M offsets flat) (hr : r ≤ M) :
    start μ offsets r = offset key N r := by
  simp only [start,H.offsets r hr,Int.toNat_natCast]

theorem stop_eq {μ : ℕ → ℤ} {key : ℕ → ℕ} {N M offsets flat r : ℕ}
    (H : Stored μ key N M offsets flat) (hr : r < M) :
    stop μ offsets r = offset key N (r+1) := by
  unfold stop
  rw [Nat.add_assoc,H.offsets (r+1) (by omega),Int.toNat_natCast]

theorem length_eq {μ : ℕ → ℤ} {key : ℕ → ℕ} {N M offsets flat r : ℕ}
    (H : Stored μ key N M offsets flat) (hr : r < M) :
    length μ offsets r = count key r N := by
  rw [length,start_eq H (Nat.le_of_lt hr),stop_eq H hr,offset_succ]
  omega

theorem indices_eq {μ : ℕ → ℤ} {key : ℕ → ℕ} {N M offsets flat r : ℕ}
    (H : Stored μ key N M offsets flat) (hr : r < M) :
    indices μ offsets flat r = bucketList μ flat (offset key N r) (count key r N) := by
  rw [indices,start_eq H (Nat.le_of_lt hr),length_eq H hr]

theorem indices_length {μ : ℕ → ℤ} {key : ℕ → ℕ} {N M offsets flat r : ℕ}
    (H : Stored μ key N M offsets flat) (hr : r < M) :
    (indices μ offsets flat r).length = count key r N := by
  rw [indices_eq H hr,bucketList_length]

theorem mem_indices {μ : ℕ → ℤ} {key : ℕ → ℕ} {N M offsets flat r i : ℕ}
    (H : Stored μ key N M offsets flat) (hkey : ∀ i < N, key i < M) (hr : r < M) :
    i ∈ indices μ offsets flat r ↔ i < N ∧ key i = r := by
  rw [indices_eq H hr]
  exact H.mem_bucketList hkey hr

theorem nodup_indices {μ : ℕ → ℤ} {key : ℕ → ℕ} {N M offsets flat r : ℕ}
    (H : Stored μ key N M offsets flat) (hkey : ∀ i < N, key i < M) (hr : r < M) :
    (indices μ offsets flat r).Nodup := by
  rw [indices_eq H hr]
  exact H.nodup_bucketList hkey hr

theorem bounds {μ : ℕ → ℤ} {key : ℕ → ℕ} {N M offsets flat r : ℕ}
    (H : Stored μ key N M offsets flat) (hkey : ∀ i < N, key i < M) (hr : r < M) :
    start μ offsets r ≤ stop μ offsets r ∧ stop μ offsets r ≤ N := by
  rw [start_eq H (Nat.le_of_lt hr),stop_eq H hr]
  exact ⟨offset_mono key N (by omega),offset_le hkey (by omega)⟩

theorem read {μ : ℕ → ℤ} {key : ℕ → ℕ} {N M offsets flat r t : ℕ}
    (H : Stored μ key N M offsets flat) (hkey : ∀ i < N, key i < M)
    (hr : r < M) (ht : t < length μ offsets r) :
    ∃ i < N, key i = r ∧ μ (flat+start μ offsets r+t) = (i : ℤ) := by
  rw [length_eq H hr] at ht
  rw [start_eq H (Nat.le_of_lt hr)]
  obtain ⟨i,hi,hki,_,hread⟩ := H.read_bucket hkey hr ht
  exact ⟨i,hi,hki,hread⟩

end ThreeSum.SourceBucketView
end

section
/-! unit: Submission.ThreeSum.WantedPairs (from Submission/Submission/ThreeSum/WantedPairs.lean) -/

/-!
# Exact output-sensitive residue join semantics

The join visits a stored right-index fiber once for each left input
position. Its output is the literal list of matching position pairs.
The count is the guarded wanted mass when the left codes include the
selected common shift and the right codes are the original output keys.
-/

namespace ThreeSum.WantedPairs

open Light SourceBuckets
open scoped BigOperators

set_option maxHeartbeats 1200000

def count (left right : ℕ → ℕ) (NR NL : ℕ) : ℕ :=
  ∑ i ∈ Finset.range NL, LightHistogram.count right (left i) NR

@[simp] theorem count_zero (left right : ℕ → ℕ) (NR : ℕ) : count left right NR 0=0 := by
  simp [count]

theorem count_succ (left right : ℕ → ℕ) (NR n : ℕ) :
    count left right NR (n+1)=count left right NR n+LightHistogram.count right (left n) NR :=
  Finset.sum_range_succ _ _

theorem count_mono (left right : ℕ → ℕ) (NR : ℕ) : Monotone (count left right NR) := by
  intro i j hij
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hij)

def row (μ : ℕ → ℤ) (offsets flat : ℕ) (left : ℕ → ℕ) (i : ℕ) : List (ℕ × ℕ) :=
  (SourceBucketView.indices μ offsets flat (left i)).map (fun j => (i,j))

def pairs (μ : ℕ → ℤ) (offsets flat : ℕ) (left : ℕ → ℕ) (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap (row μ offsets flat left)

@[simp] theorem pairs_zero (μ : ℕ → ℤ) (offsets flat : ℕ) (left : ℕ → ℕ) :
    pairs μ offsets flat left 0=[] := rfl

theorem pairs_succ (μ : ℕ → ℤ) (offsets flat : ℕ) (left : ℕ → ℕ) (n : ℕ) :
    pairs μ offsets flat left (n+1)=pairs μ offsets flat left n++row μ offsets flat left n := by
  simp only [pairs,List.range_succ,List.flatMap_append,List.flatMap_cons,
    List.flatMap_nil,List.append_nil]

theorem row_length {μ : ℕ → ℤ} {offsets flat NR M i : ℕ} {left right : ℕ → ℕ}
    (H : Stored μ right NR M offsets flat) (hi : left i < M) :
    (row μ offsets flat left i).length=LightHistogram.count right (left i) NR := by
  rw [row,List.length_map,SourceBucketView.indices_length H hi]

theorem pairs_length {μ : ℕ → ℤ} {offsets flat NR M : ℕ} {left right : ℕ → ℕ}
    (H : Stored μ right NR M offsets flat) : ∀ n,
    (∀ i < n, left i < M) →
      (pairs μ offsets flat left n).length=count left right NR n := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hleft
    rw [pairs_succ,List.length_append,ih (fun i hi => hleft i (by omega)),
      row_length H (hleft n (by omega)),count_succ]

theorem mem_pairs {μ : ℕ → ℤ} {offsets flat NR NL M i j : ℕ} {left right : ℕ → ℕ}
    (H : Stored μ right NR M offsets flat) (hl : ∀ a < NL, left a < M)
    (hr : ∀ b < NR, right b < M) :
    (i,j) ∈ pairs μ offsets flat left NL ↔ i < NL ∧ j < NR ∧ right j=left i := by
  constructor
  · intro hh
    obtain ⟨a,ha,hb⟩ := List.mem_flatMap.mp hh
    have ha' : a < NL := List.mem_range.mp ha
    obtain ⟨b,hb,he⟩ := List.mem_map.mp hb
    have hai : a=i := congrArg Prod.fst he
    have hbj : b=j := congrArg Prod.snd he
    subst a
    subst b
    exact ⟨ha',(SourceBucketView.mem_indices H hr (hl i ha')).mp hb⟩
  · rintro ⟨hi,hj,hkey⟩
    apply List.mem_flatMap.mpr
    refine ⟨i,List.mem_range.mpr hi,?_⟩
    apply List.mem_map.mpr
    exact ⟨j,(SourceBucketView.mem_indices H hr (hl i hi)).mpr ⟨hj,hkey⟩,rfl⟩

theorem pairs_nodup {μ : ℕ → ℤ} {offsets flat NR NL M : ℕ} {left right : ℕ → ℕ}
    (H : Stored μ right NR M offsets flat) (hl : ∀ a < NL, left a < M)
    (hr : ∀ b < NR, right b < M) : (pairs μ offsets flat left NL).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro i hi
    exact (SourceBucketView.nodup_indices H hr (hl i (List.mem_range.mp hi))).map
      (fun _ _ he => congrArg Prod.snd he)
  · apply (List.nodup_range (n := NL)).imp
    intro i j hij
    apply List.disjoint_left.mpr
    intro p hp hq
    obtain ⟨a,_,ha⟩ := List.mem_map.mp hp
    obtain ⟨b,_,hb⟩ := List.mem_map.mp hq
    exact hij ((congrArg Prod.fst ha).trans (congrArg Prod.fst hb).symm)

def cells (ps : List (ℕ × ℕ)) : List ℤ := ps.flatMap (fun p => [p.1,p.2])

theorem cells_length (ps : List (ℕ × ℕ)) : (cells ps).length=2*ps.length := by
  induction ps with
  | nil => simp [cells]
  | cons p ps ih => simp only [cells,List.flatMap_cons,List.length_append,List.length_cons,List.length_nil] at *; omega

theorem cells_append (as bs : List (ℕ × ℕ)) : cells (as++bs)=cells as++cells bs :=
  List.flatMap_append ..

theorem row_segment {μ ν : ℕ → ℤ} {offsets flat NR M i dst previous : ℕ}
    {left right : ℕ → ℕ} (H : Stored μ right NR M offsets flat)
    (hr : ∀ j < NR, right j < M) (hi : left i < M)
    (hout : ∀ t < LightHistogram.count right (left i) NR,
      ν (dst+2*(previous+t))=(i : ℤ) ∧
      ν (dst+2*(previous+t)+1)=μ (flat+offset right NR (left i)+t)) :
    Seg ν (dst+2*previous) (cells (row μ offsets flat left i)) := by
  unfold cells row
  rw [List.flatMap_map]
  apply LocalKeyArraySemantics.seg_flatMap_rows _ _ 2 (dst+2*previous) (by simp)
  intro j hj a ha
  have hj' : j < LightHistogram.count right (left i) NR := by
    simpa only [SourceBucketView.indices_length H hi] using hj
  obtain ⟨b,hb,hkb,hpos,hread⟩ := H.read_bucket hr hi hj'
  have hindex : (SourceBucketView.indices μ offsets flat (left i))[j]=b := by
    simp only [SourceBucketView.indices_eq H hi,bucketList,List.getElem_ofFn]
    rw [hread,Int.toNat_natCast]
  have haddress : dst+2*previous+j*2=dst+2*(previous+j) := by ring
  have hacases : a=0 ∨ a=1 := by omega
  rcases hacases with rfl | rfl
  · change ν (dst+2*previous+j*2+0)=(i : ℤ)
    simpa only [Nat.add_zero,haddress] using (hout j hj').1
  · change ν (dst+2*previous+j*2+1)=
      ((SourceBucketView.indices μ offsets flat (left i))[j] : ℤ)
    rw [haddress,hindex]
    exact (hout j hj').2.trans hread

theorem residue_eq_iff {M : ℕ} (hM : 0 < M) (a b d : ℤ) :
    LightResidues.residue M 1 b=LightResidues.residue M 1 (a+d) ↔ (M : ℤ) ∣ a+d-b := by
  rw [← Nat.cast_inj (R := ℤ),LightResidues.residue_cast hM,
    LightResidues.residue_cast hM,one_mul,one_mul]
  exact Int.modEq_iff_dvd

theorem count_modulo (M : ℕ) (hM : 0 < M) (as bs : List ℤ) (d : ℤ) :
    count (fun i => LightResidues.residue M 1 (as.getD i 0+d))
      (fun j => LightResidues.residue M 1 (bs.getD j 0)) bs.length as.length =
      ∑ i : Fin as.length, ∑ j : Fin bs.length,
        if (M : ℤ) ∣ as.getD i.val 0+d-bs.getD j.val 0 then 1 else 0 := by
  unfold count LightHistogram.count
  simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  simp only [residue_eq_iff hM]

theorem count_global (M : ℕ) (hM : 0 < M) (as : List ℤ) (h J : ℕ) (d : ℤ) :
    count (fun i => LightResidues.residue M 1 (as.getD i 0+d))
      (fun j => LightResidues.residue M 1 ((GlobalKeyEnumeration.globalKeys h J).getD j 0))
      (GlobalKeyEnumeration.globalKeys h J).length as.length =
      GlobalKeyOffset.wantedCount M as h J d := by
  rw [count_modulo M hM,GlobalKeyOffset.wantedCount_eq_divisibility,
    GlobalKeyOffset.keys_length_records]
  apply Finset.sum_congr rfl
  intro i _
  apply Fintype.sum_equiv (GlobalKeyOffset.recordEquiv h J)
  intro j
  simp only [GlobalKeyOffset.key_getD_record]

theorem selected_join_bound (M : ℕ) [NeZero M] (P : ℤ) (xs : List ℤ) (h J : ℕ) :
    M*count
      (fun i => LightResidues.residue M 1
        ((RawAKeyLists.keys P xs).getD i 0+RawAKeyLists.selected M P xs h J))
      (fun j => LightResidues.residue M 1 ((GlobalKeyEnumeration.globalKeys h J).getD j 0))
      (GlobalKeyEnumeration.globalKeys h J).length (RawAKeyLists.keys P xs).length ≤
      3*xs.length*(GlobalEncoding.scheduleSize h^J*LocalCoverBounds.outputCount (512*h) h^J) := by
  rw [count_global M (Nat.pos_of_ne_zero (NeZero.ne M)),RawAKeyLists.wantedCount_eq_guardedCount]
  exact RawAKeyLists.selected_guarded_bound M P xs h J

end ThreeSum.WantedPairs
end

section
/-! unit: Submission.ThreeSum.LightWantedJoin (from Submission/Submission/ThreeSum/LightWantedJoin.lean) -/

/-!
# A literal output-sensitive join of original-position residue arrays

The host reads each left code and visits only its matching retained right
fiber. Recursion gives a sum of actual row costs; it never charges or scans
the full left/right Cartesian product. The output contains every matching
original-position pair exactly once.
-/

namespace ThreeSum.LightWantedJoin

open Light SourceBuckets WantedPairs

set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

/-- Left codes, right offsets, right indices, left/right lengths, modulus,
and first output address. -/
def body (pSelf pRow : ℕ) : Stmt :=
  .ite ((Cond.lt (k 0 ) ( v 3)))
    ((Stmt.seq (.call pSelf [v 0,v 1,v 2,(Expr.op Op.sub (v 3 ) ( k 1)),v 4,v 5,v 6] 7 ) (Stmt.seq (
      .set 8 ((Expr.op Op.sub (v 3 ) ( k 1))) ) (Stmt.seq (
      .set 9 (M ((Expr.op Op.add (v 0 ) ( v 8)))) ) (Stmt.seq (
      .set 10 (M ((Expr.op Op.add (v 1 ) ( v 9)))) ) (Stmt.seq (
      .set 11 ((Expr.op Op.sub (M ((Expr.op Op.add (Expr.op Op.add (v 1 ) ( v 9 )) ( k 1))) ) ( v 10))) ) (Stmt.seq (
      .call pRow [v 8,v 2,v 10,v 11,v 6,v 7] 12 ) (
      .set 0 ((Expr.op Op.add (v 7 ) ( v 11)))))))))))
    (.set 0 (k 0))

def time (left right : ℕ → ℕ) (NR : ℕ) : ℕ → ℕ
  | 0 => 50
  | n+1 => time left right NR n+LightWantedRow.time (LightHistogram.count right (left n) NR)+250

theorem time_bound (left right : ℕ → ℕ) (NR n : ℕ) :
    time left right NR n ≤ 400*(n+count left right NR n+1) := by
  induction n with
  | zero => simp [time]
  | succ n ih => rw [time,count_succ]; unfold LightWantedRow.time; omega

variable {lim : Limits} {P : Program}

theorem meets {pMain pRow keys offsets flat NR M dst : ℕ}
    (hmain : P[pMain]? = some (body pMain pRow))
    (hrow : P[pRow]? = some LightWantedRow.body)
    (left right : ℕ → ℕ) (hright : ∀ j < NR, right j < M) :
    ∀ n d : ℕ, ∀ μ : ℕ → ℤ,
      (lim.space : ℤ) ≤ lim.word → keys+n ≤ dst → offsets+M+1 ≤ dst → flat+NR ≤ dst →
      dst+2*count left right NR n ≤ lim.space → d+n+2 ≤ lim.depth →
      (∀ i < n, left i < M) → (∀ i < n, μ (keys+i)=(left i : ℤ)) →
      Stored μ right NR M offsets flat →
      Meets lim P pMain d [keys,offsets,flat,n,NR,M,dst] μ (time left right NR n)
        (fun r ν => r=(count left right NR n : ℤ) ∧
          Seg ν dst (cells (pairs μ offsets flat left n)) ∧ Kept μ ν dst) := by
  intro n
  induction n with
  | zero =>
    intro d μ hw hkeys hoffsets hflat hspace hd hleft hread H
    apply Meets.of_body hmain
    unfold body time
    refine Ends.iteLast (fun h => False.elim (by simpa using h)) (fun _ => ?_)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨rfl,by simp [cells],fun _ _ => rfl⟩
  | succ n ih =>
    intro d μ hw hkeys hoffsets hflat hspace hd hleft hread H
    let previous := count left right NR n
    let size := LightHistogram.count right (left n) NR
    let start := offset right NR (left n)
    have htotal : count left right NR (n+1)=previous+size := count_succ left right NR n
    have hspace' : dst+2*(previous+size) ≤ lim.space := by rwa [htotal] at hspace
    have hcode := hleft n (by omega)
    have hstart : start ≤ NR := offset_le hright (by omega)
    have hend : start+size ≤ NR := by
      have hh := offset_le hright (show left n+1 ≤ M by omega)
      rw [offset_succ] at hh
      exact hh
    have hprevious : previous ≤ count left right NR (n+1) := count_mono left right NR (by omega)
    have hpreviousWord : (previous : ℤ) ≤ lim.word :=
      (Int.ofNat_le.mpr (show previous ≤ lim.space by omega)).trans hw
    have hsizeWord : (size : ℤ) ≤ lim.word :=
      (Int.ofNat_le.mpr (show size ≤ lim.space by omega)).trans hw
    apply Meets.of_body hmain
    unfold body time
    refine Ends.iteLast (fun _ => ?_) (fun h => False.elim (by simp at h))
    have hprev := ih (d+1) μ hw (by omega) hoffsets hflat (by omega) (by omega)
      (fun i hi => hleft i (by omega)) (fun i hi => hread i (by omega)) H
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hprev _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hprev ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightWantedRow.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightWantedRow.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightWantedRow.time] <;> omega)
      on_goal -1 => (rintro prev μ₁ ⟨hprev,hstored,hkeep₁⟩; try with_unfolding_none refine Ends.skip ?_))
    have hreadCode : μ₁ (keys+n)=(left n : ℤ) :=
      (hkeep₁ _ (by omega)).trans (hread n (by omega))
    have hreadCodeZ : μ₁ (((keys : ℤ)+(n : ℤ)).toNat)=(left n : ℤ) := by
      rw [show ((keys : ℤ)+(n : ℤ)).toNat=keys+n by omega]
      exact hreadCode
    have hreadStart : μ₁ (offsets+left n)=(start : ℤ) :=
      (hkeep₁ _ (by omega)).trans (H.offsets (left n) (by omega))
    have hreadStartZ : μ₁ (((offsets : ℤ)+(left n : ℤ)).toNat)=(start : ℤ) := by
      rw [show ((offsets : ℤ)+(left n : ℤ)).toNat=offsets+left n by omega]
      exact hreadStart
    have hreadStop : μ₁ (offsets+left n+1)=((start+size : ℕ) : ℤ) := by
      rw [hkeep₁ _ (by omega),Nat.add_assoc,H.offsets (left n+1) (by omega),offset_succ]
    have hreadStopZ : μ₁ (((offsets : ℤ)+(left n : ℤ)+1).toNat)=((start+size : ℕ) : ℤ) := by
      rw [show ((offsets : ℤ)+(left n : ℤ)+1).toNat=offsets+left n+1 by omega]
      exact hreadStop
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (n : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightWantedRow.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightWantedRow.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightWantedRow.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (left n : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hreadCodeZ, LightWantedRow.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hreadCodeZ, LightWantedRow.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hreadCodeZ, LightWantedRow.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (start : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hreadStartZ, LightWantedRow.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hreadStartZ, LightWantedRow.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hreadStartZ, LightWantedRow.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (size : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hreadStopZ, LightWantedRow.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hreadStopZ, LightWantedRow.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hreadStopZ, LightWantedRow.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    have hflatRead (t : ℕ) (ht : t < size) : μ₁ (flat+start+t)=μ (flat+start+t) :=
      hkeep₁ _ (by omega)
    have hrowValues (t : ℕ) (ht : t < size) : |μ₁ (flat+start+t)| ≤ lim.word := by
      obtain ⟨j,hj,_,_,hjRead⟩ := H.read_bucket hright hcode ht
      rw [hflatRead t ht,hjRead,Int.abs_natCast]
      exact (Int.ofNat_le.mpr (show j ≤ lim.space by omega)).trans hw
    have hc := LightWantedRow.meets (d := d+1) (μ := μ₁) (left := n) (src := flat)
      (start := start) (n := size) (dst := dst) (previous := previous)
      hrow hw (by omega) hspace'
      ((Int.ofNat_le.mpr (show n ≤ lim.space by omega)).trans hw) hrowValues
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hc ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hprev, previous, size, LightWantedRow.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hprev, previous, size, LightWantedRow.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hprev, previous, size, LightWantedRow.time] <;> omega)
      on_goal -1 => (rintro unused μ₂ ⟨hout,hkeep₂⟩; try with_unfolding_none refine Ends.skip ?_))
    have hnew : Seg μ₂ (dst+2*previous) (cells (row μ offsets flat left n)) := by
      apply row_segment H hright hcode
      intro t ht
      exact ⟨(hout t ht).1,(hout t ht).2.trans (hflatRead t ht)⟩
    have holdLen : (cells (pairs μ offsets flat left n)).length=2*previous := by
      rw [cells_length,pairs_length H n (fun i hi => hleft i (by omega))]
    have hold : Seg μ₂ dst (cells (pairs μ offsets flat left n)) :=
      hstored.of_sameOutside hkeep₂ (Or.inl (by rw [holdLen]))
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (count left right NR (n+1) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, htotal, hprev, previous, size, LightWantedRow.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [htotal, hprev, previous, size, LightWantedRow.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, htotal, hprev, previous, size, LightWantedRow.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨rfl,?_,?_⟩
    · rw [pairs_succ,cells_append]
      apply seg_append.mpr
      exact ⟨hold,by simpa only [holdLen] using hnew⟩
    · intro a ha
      change μ₂ a=μ a
      exact (hkeep₂ a (Or.inl (by omega))).trans (hkeep₁ a ha)

def program : Program := [body 0 1,LightWantedRow.body]

theorem program_meets {keys offsets flat NR M dst n d : ℕ} {μ : ℕ → ℤ}
    (left right : ℕ → ℕ) (hright : ∀ j < NR, right j < M)
    (hw : (lim.space : ℤ) ≤ lim.word) (hkeys : keys+n ≤ dst)
    (hoffsets : offsets+M+1 ≤ dst) (hflat : flat+NR ≤ dst)
    (hspace : dst+2*count left right NR n ≤ lim.space) (hd : d+n+2 ≤ lim.depth)
    (hleft : ∀ i < n, left i < M) (hread : ∀ i < n, μ (keys+i)=(left i : ℤ))
    (H : Stored μ right NR M offsets flat) :
    Meets lim program 0 d [keys,offsets,flat,n,NR,M,dst] μ (time left right NR n)
      (fun r ν => r=(count left right NR n : ℤ) ∧
        Seg ν dst (cells (pairs μ offsets flat left n)) ∧ Kept μ ν dst) :=
  meets rfl rfl left right hright n d μ hw hkeys hoffsets hflat hspace hd hleft hread H

end ThreeSum.LightWantedJoin
end

section
/-! unit: Submission.ThreeSum.WantedResidueKeys (from Submission/Submission/ThreeSum/WantedResidueKeys.lean) -/

/-!
# The actual residue scans and the selected wanted mass

The two-remainder source scanner specializes to an ordinary shifted residue
when its moduli agree. Its actual fiber count is exactly the incidence mass
minimized by the original signed-array offset program.
-/

namespace ThreeSum.WantedResidueKeys

open Light
open scoped BigOperators

def code (M : ℕ) (shift x : ℤ) : ℕ := LightSourceResidues.key M M shift x

theorem code_eq_residue (M : ℕ) (shift x : ℤ) :
    code M shift x=LightResidues.residue M 1 (x+shift) := by
  simp only [code,LightSourceResidues.key,LightResidues.residue,one_mul]
  congr 1
  rw [Int.add_emod,Int.emod_emod,← Int.add_emod]

theorem code_lt {M : ℕ} (hM : 0 < M) (shift x : ℤ) : code M shift x < M :=
  LightSourceResidues.key_lt hM shift x

theorem code_eq_iff {M : ℕ} (hM : 0 < M) (a b shift : ℤ) :
    code M 0 b=code M shift a ↔ (M : ℤ) ∣ a+shift-b := by
  rw [code_eq_residue,code_eq_residue,add_zero]
  exact WantedPairs.residue_eq_iff hM a b shift

def total (M : ℕ) (left right : ℕ → ℤ) (NL NR : ℕ) (shift : ℤ) : ℕ :=
  WantedPairs.count (fun i => code M shift (left i)) (fun j => code M 0 (right j)) NR NL

theorem total_eq_pairMass (M : ℕ) (hM : 0 < M) (left right : ℕ → ℤ)
    (NL NR : ℕ) (shift : ℤ) :
    total M left right NL NR shift =
      Histograms.pairMass (Finset.range NL) (Finset.range NR)
        (fun i => (left i : ZMod M)) (fun j => (right j : ZMod M))
        (fun _ => 1) (fun _ => 1) (shift : ZMod M) := by
  unfold total WantedPairs.count LightHistogram.count Histograms.pairMass
  simp only [Finset.card_eq_sum_ones,Finset.sum_filter,one_mul,
    code_eq_iff hM,GlobalKeyOffset.residue_relation_iff]

theorem selected_total_bound (M : ℕ) [NeZero M] (left right : ℕ → ℤ) (NL NR : ℕ) :
    M*total M left right NL NR (LightOriginalOffset.selected M left right NL NR) ≤ NL*NR := by
  rw [total_eq_pairMass M (Nat.pos_of_ne_zero (NeZero.ne M))]
  simpa only [Int.cast_natCast] using LightOriginalOffset.selected_pairMass_bound M left right NL NR

theorem selected_congr {M NL NR : ℕ} [NeZero M] {left left' right right' : ℕ → ℤ}
    (hleft : ∀ i < NL, left i=left' i) (hright : ∀ i < NR, right i=right' i) :
    LightOriginalOffset.selected M left right NL NR=
      LightOriginalOffset.selected M left' right' NL NR := by
  unfold LightOriginalOffset.selected
  rw [ModuloCounts.signedHistogram_congr (p := M) (c := 1) hleft,
    ModuloCounts.signedHistogram_congr (p := M) (c := 1) hright]

theorem total_raw_global (M : ℕ) (P : ℤ) (xs : List ℤ) (h J : ℕ) (shift : ℤ) :
    total M (fun i => (RawAKeyLists.keys P xs).getD i 0)
      (fun j => (GlobalKeyEnumeration.globalKeys h J).getD j 0)
      (RawAKeyLists.keys P xs).length (GlobalKeyEnumeration.globalKeys h J).length shift =
    WantedPairs.count
      (fun i => LightResidues.residue M 1 ((RawAKeyLists.keys P xs).getD i 0+shift))
      (fun j => LightResidues.residue M 1 ((GlobalKeyEnumeration.globalKeys h J).getD j 0))
      (GlobalKeyEnumeration.globalKeys h J).length (RawAKeyLists.keys P xs).length := by
  simp only [total,code_eq_residue,add_zero]

end ThreeSum.WantedResidueKeys
end

section
/-! unit: Submission.ThreeSum.LightSourceBucketOffsets (from Submission/Submission/ThreeSum/LightSourceBucketOffsets.lean) -/

/-!
# Actual prefix offsets and initial scatter cursors

One linear scan of the retained count histogram writes all M+1 bucket
offsets and the M initial cursors. Original arrays before the output remain
untouched; no bucket is found by searching its original indices.
-/

namespace ThreeSum.LightSourceBucketOffsets

open Light SourceBuckets LightHistogram

set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

def body : Stmt :=
  (Stmt.seq (
  .set 6 (k 0) ) (Stmt.seq (
  .for 5 (v 3) (
    (Stmt.seq (
    .store ((Expr.op Op.add (v 1 ) ( v 5))) (v 6) ) (Stmt.seq (
    .store ((Expr.op Op.add (v 2 ) ( v 5))) (v 6) ) (
    .set 6 ((Expr.op Op.add (v 6 ) ( M ((Expr.op Op.add (v 0 ) ( v 5)))))))))) ) (
  .store ((Expr.op Op.add (v 1 ) ( v 3))) (v 6)
)))

def time (M : ℕ) : ℕ := 120*M+120

def Inv (μ : ℕ → ℤ) (key : ℕ → ℕ) (hist offsets cursor M N j : ℕ) (σ : State) : Prop :=
  ∃ ν : ℕ → ℤ, σ = ⟨frame [hist,offsets,cursor,M,N,j,offset key N j],ν⟩ ∧
    (∀ r < j, ν (offsets+r) = (offset key N r : ℤ) ∧
      ν (cursor+r) = (offset key N r : ℤ)) ∧
    SameOutside μ ν offsets (cursor+M-offsets)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem meets {pMain : ℕ} (hmain : P[pMain]? = some body)
    {μ : ℕ → ℤ} {hist offsets cursor M N : ℕ} (key : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hN : (N : ℤ) ≤ lim.word)
    (hhist : hist+M ≤ offsets) (hoffsets : offsets+M+1 ≤ cursor)
    (hspace : cursor+M ≤ lim.space)
    (hkey : ∀ i < N, key i < M)
    (hread : ∀ r < M, μ (hist+r) = (count key r N : ℤ)) :
    Meets lim P pMain d [hist,offsets,cursor,M,N] μ (time M)
      (fun _ ν => (∀ r ≤ M, ν (offsets+r) = (offset key N r : ℤ)) ∧
        (∀ r < M, ν (cursor+r) = (offset key N r : ℤ)) ∧
        SameOutside μ ν offsets (cursor+M-offsets)) := by
  have hval : (offset key N M : ℤ) ≤ lim.word := by
    rw [offset_total hkey]
    exact hN
  apply Meets.of_body hmain
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen 0 ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine Ends.pieceThen (Ends.for (Inv μ key hist offsets cursor M N) M 100
    ?start ?round ?done ?bound (Q := Inv μ key hist offsets cursor M N M)
    (T := 120*M+10) (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))) ?finish
  case start =>
    refine ⟨μ,?_,?_,SameOutside.refl⟩
    · simp [update_frame_setLocal]
    · intro r hr; omega
  case round =>
    rintro i _ hi _ ⟨ν,rfl,written,kept⟩
    have hread' : ν (hist+i) = (count key i N : ℤ) :=
      (kept _ (Or.inl (by omega))).trans (hread i hi)
    have ho := offset_le hkey (show i ≤ M by omega)
    have hn := offset_le hkey (show i+1 ≤ M by omega)
    have hoWord := (Int.ofNat_le.mpr ho).trans hN
    have hnWord := (Int.ofNat_le.mpr hn).trans hN
    have hcWord := (Int.ofNat_le.mpr (count_le key i N)).trans hN
    have hsum : (offset key N i : ℤ)+(count key i N : ℤ) = (offset key N (i+1) : ℤ) := by
      rw [offset_succ,Nat.cast_add]
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (offsets+i) (offset key N i : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (cursor+i) (offset key N i : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    have hread'' : Function.update (Function.update ν (offsets+i) (offset key N i : ℤ))
        (cursor+i) (offset key N i : ℤ) (hist+i) = (count key i N : ℤ) := by
      rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega),hread']
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (offset key N (i+1) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hread'', hsum, ]; first | omega | (ring_nf; omega)) | omega | (simp [hread'', hsum] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hread'', hsum] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨by simp,Function.update (Function.update ν (offsets+i) (offset key N i : ℤ))
      (cursor+i) (offset key N i : ℤ),by simp [update_frame_setLocal],?_,?_⟩
    · intro r hr
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr | rfl
      · constructor
        · rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
          exact (written r hr).1
        · rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
          exact (written r hr).2
      · constructor
        · rw [Function.update_of_ne (by omega),Function.update_self]
        · exact Function.update_self ..
    · intro a ha
      rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
      exact kept a ha
  case done =>
    intro σ _ hs
    exact hs
  case bound =>
    rintro i _ hi _ ⟨ν,rfl,_,_⟩
    simp
  case finish =>
    rintro _ ⟨ν,rfl,written,kept⟩
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (offsets+M) (offset key N M : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    dsimp only
    refine ⟨?_,?_,?_⟩
    · intro r hr
      rcases lt_or_eq_of_le hr with hr | rfl
      · rw [Function.update_of_ne (by omega)]
        exact (written r hr).1
      · exact Function.update_self ..
    · intro r hr
      rw [Function.update_of_ne (by omega)]
      exact (written r hr).2
    · intro a ha
      rw [Function.update_of_ne (by omega)]
      exact kept a ha

def program : Program := [body]

end ThreeSum.LightSourceBucketOffsets
end

section
/-! unit: Submission.ThreeSum.LightSourceBucketScatter (from Submission/Submission/ThreeSum/LightSourceBucketScatter.lean) -/

/-!
# Actual linear scatter of original indices into residue buckets

Each original physical index is stored exactly once at its current bucket
cursor; that cursor is incremented. The position proof supplies complete,
duplicate-free fibers and charges one constant-time iteration per input.
-/

namespace ThreeSum.LightSourceBucketScatter

open Light SourceBuckets LightHistogram

set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

def body : Stmt :=
  .for 5 (v 3) (
    (Stmt.seq (
    .set 6 (M ((Expr.op Op.add (v 0 ) ( v 5)))) ) (Stmt.seq (
    .set 7 (M ((Expr.op Op.add (v 1 ) ( v 6)))) ) (Stmt.seq (
    .store ((Expr.op Op.add (v 2 ) ( v 7))) (v 5) ) (
    .store ((Expr.op Op.add (v 1 ) ( v 6))) ((Expr.op Op.add (v 7 ) ( k 1))))))))

def time (N : ℕ) : ℕ := 120*N+20

def Inv (μ : ℕ → ℤ) (key : ℕ → ℕ) (keys cursor flat N M i : ℕ) (σ : State) : Prop :=
  ∃ (k q : ℤ) (ν : ℕ → ℤ), σ = ⟨frame [keys,cursor,flat,N,M,i,k,q],ν⟩ ∧
    (∀ r < M, ν (cursor+r) = ((offset key N r+count key r i : ℕ) : ℤ)) ∧
    (∀ j < i, ν (flat+position key N j) = (j : ℤ)) ∧
    SameOutside μ ν cursor (flat+N-cursor)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem meets {pMain : ℕ} (hmain : P[pMain]? = some body)
    {μ : ℕ → ℤ} {keys cursor flat N M : ℕ} (key : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hkeys : keys+N ≤ cursor) (hcursor : cursor+M ≤ flat) (hspace : flat+N ≤ lim.space)
    (hkey : ∀ i < N, key i < M)
    (hread : ∀ i < N, μ (keys+i) = (key i : ℤ))
    (hzero : ∀ r < M, μ (cursor+r) = (offset key N r : ℤ)) :
    Meets lim P pMain d [keys,cursor,flat,N,M] μ (time N)
      (fun _ ν => (∀ i < N, ν (flat+position key N i) = (i : ℤ)) ∧
        (∀ r < M, ν (cursor+r) = (offset key N (r+1) : ℤ)) ∧
        SameOutside μ ν cursor (flat+N-cursor)) := by
  apply Meets.of_body hmain
  unfold body time
  refine Ends.for (Inv μ key keys cursor flat N M) N 112 ?start ?round ?done ?bound
  case start =>
    refine ⟨0,0,μ,?_,?_,?_,SameOutside.refl⟩
    · exact congrArg (fun loc => (⟨loc,μ⟩ : State))
        ((update_frame_setLocal _ _ _).trans (frame_append_zeros _ 2).symm)
    · simpa only [count_zero,Nat.add_zero] using hzero
    · intro j hj; omega
  case round =>
    rintro i _ hi _ ⟨k,q,ν,rfl,cursors,written,kept⟩
    have hki := hkey i hi
    have hread' : ν (keys+i) = (key i : ℤ) :=
      (kept _ (Or.inl (by omega))).trans (hread i hi)
    have hcur : ν (cursor+key i) = (position key N i : ℤ) := cursors (key i) hki
    have hpos := position_lt hkey hi
    have hkiWord : (key i : ℤ) ≤ lim.word :=
      (by exact_mod_cast (show key i ≤ lim.space by omega) : (key i : ℤ) ≤ lim.space).trans hw
    have hposWord : (position key N i : ℤ) ≤ lim.word :=
      (by exact_mod_cast (show position key N i ≤ lim.space by omega) :
        (position key N i : ℤ) ≤ lim.space).trans hw
    have hnextWord : (position key N i+1 : ℤ) ≤ lim.word :=
      (by exact_mod_cast (show position key N i+1 ≤ lim.space by omega) :
        (position key N i+1 : ℤ) ≤ lim.space).trans hw
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (key i : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hread', ]; first | omega | (ring_nf; omega)) | omega | (simp [hread'] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hread'] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (position key N i : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hcur, ]; first | omega | (ring_nf; omega)) | omega | (simp [hcur] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hcur] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (flat+position key N i) (i : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (cursor+key i) (position key N i+1 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨by simp,key i,position key N i,
      Function.update (Function.update ν (flat+position key N i) (i : ℤ))
        (cursor+key i) (position key N i+1 : ℕ),
      by simp [update_frame_setLocal],?_,?_,?_⟩
    · intro r hr
      rw [count_succ]
      by_cases he : key i = r
      · subst r
        rw [Function.update_self]
        simp only [ite_true,position,Nat.cast_add,Nat.cast_one]
        ring
      · rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega),cursors r hr]
        simp only [he,ite_false,Nat.add_zero]
    · intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · have hne : position key N j ≠ position key N i := by
          intro he
          have hh := position_injective (show j < N by omega) hi he
          omega
        rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
        exact written j hj
      · rw [Function.update_of_ne (by omega),Function.update_self]
    · intro a ha
      rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
      exact kept a ha
  case done =>
    rintro _ _ ⟨k,q,ν,rfl,cursors,written,kept⟩
    refine ⟨written,?_,kept⟩
    intro r hr
    rw [offset_succ]
    exact cursors r hr
  case bound =>
    rintro i _ hi _ ⟨k,q,ν,rfl,_,_,_⟩
    simp

def program : Program := [body]

end ThreeSum.LightSourceBucketScatter
end

section
/-! unit: Submission.ThreeSum.LightSourceBucketFromHistogram (from Submission/Submission/ThreeSum/LightSourceBucketFromHistogram.lean) -/

/-!
# Retained code/count arrays to exact contiguous original-index buckets

This actual three-procedure program is generic in the residue code function.
It constructs prefix offsets and scatters every physical index exactly once.
The code and count arrays are retained for source stages and later joins.
-/

namespace ThreeSum.LightSourceBucketFromHistogram

open Light SourceBuckets LightHistogram

set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

/-- Arguments: code array, histogram, offsets, cursor scratch, flat index
output, input count, residue count. -/
def body (pOffsets pScatter : ℕ) : Stmt :=
  (Stmt.seq (
  .call pOffsets [v 1,v 2,v 3,v 6,v 5] 7 ) (
  .call pScatter [v 0,v 3,v 4,v 5,v 6] 7
))

def time (N M : ℕ) : ℕ :=
  LightSourceBucketOffsets.time M+LightSourceBucketScatter.time N+80

structure Procs (P : Program) (pMain : ℕ) where
  pOffsets : ℕ
  pScatter : ℕ
  offsets : P[pOffsets]? = some LightSourceBucketOffsets.body
  scatter : P[pScatter]? = some LightSourceBucketScatter.body
  main : P[pMain]? = some (body pOffsets pScatter)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem Procs.meets {pMain : ℕ} (C : Procs P pMain)
    {μ : ℕ → ℤ} {keys hist offsets cursor flat N M : ℕ} (key : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d < lim.depth)
    (hkeys : keys+N ≤ offsets) (hhist : hist+M ≤ offsets)
    (hoffsets : offsets+M+1 ≤ cursor) (hcursor : cursor+M ≤ flat)
    (hspace : flat+N ≤ lim.space)
    (hkey : ∀ i < N, key i < M)
    (hread : ∀ i < N, μ (keys+i) = (key i : ℤ))
    (hhistRead : ∀ r < M, μ (hist+r) = (count key r N : ℤ)) :
    Meets lim P pMain d [keys,hist,offsets,cursor,flat,N,M] μ (time N M)
      (fun _ ν => Stored ν key N M offsets flat ∧ Kept μ ν offsets ∧
        SameOutside μ ν offsets (flat+N-offsets)) := by
  have hN : (N : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (show N ≤ lim.space by omega)).trans hw
  apply Meets.of_body C.main
  unfold body time
  have ho := LightSourceBucketOffsets.meets (d := d+1) C.offsets (μ := μ)
    (hist := hist) (offsets := offsets) (cursor := cursor) (M := M) (N := N)
    key hw hN hhist hoffsets (by omega) hkey hhistRead
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (ho _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen ho ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightSourceBucketOffsets.time, LightSourceBucketScatter.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightSourceBucketOffsets.time, LightSourceBucketScatter.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightSourceBucketOffsets.time, LightSourceBucketScatter.time] <;> omega)
      on_goal -1 => (rintro r ν₁ ⟨offRead,curRead,kept₁⟩; try with_unfolding_none refine Ends.skip ?_))
  have hr : ∀ i < N, ν₁ (keys+i) = (key i : ℤ) := by
    intro i hi
    exact (kept₁ _ (Or.inl (by omega))).trans (hread i hi)
  have hs := LightSourceBucketScatter.meets (d := d+1) C.scatter (μ := ν₁)
    (keys := keys) (cursor := cursor) (flat := flat) (N := N) (M := M)
    key hw (by omega) hcursor hspace hkey hr curRead
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hs _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hs ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightSourceBucketOffsets.time, LightSourceBucketScatter.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightSourceBucketOffsets.time, LightSourceBucketScatter.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightSourceBucketOffsets.time, LightSourceBucketScatter.time] <;> omega)
      on_goal -1 => (rintro r ν₂ ⟨indices,_,kept₂⟩; try with_unfolding_none refine Ends.skip ?_))
  refine ⟨⟨?_,indices⟩,?_,?_⟩
  · intro r hr
    exact (kept₂ _ (Or.inl (by omega))).trans (offRead r hr)
  · intro a ha
    exact (kept₂ a (Or.inl (by omega))).trans (kept₁ a (Or.inl ha))
  · intro a ha
    exact (kept₂ a (by omega)).trans (kept₁ a (by omega))

def program : Program :=
  [body 1 2,LightSourceBucketOffsets.body,LightSourceBucketScatter.body]

def programProcs : Procs program 0 := ⟨1,2,rfl,rfl,rfl⟩

theorem time_bound (N M : ℕ) : time N M ≤ 220*(N+M+1) := by
  unfold time LightSourceBucketOffsets.time LightSourceBucketScatter.time
  omega

end ThreeSum.LightSourceBucketFromHistogram
end

section
/-! unit: Submission.ThreeSum.LightSourceBucketBuild (from Submission/Submission/ThreeSum/LightSourceBucketBuild.lean) -/

/-!
# Actual contiguous buckets from a generic residue-code array

This fixed program constructs its own count histogram, then exact prefix
offsets and an index scatter. No caller-supplied bucket lengths or lists are
assumed. It is shared by source extraction and output-sensitive residue joins.
-/

namespace ThreeSum.LightSourceBucketBuild

open Light SourceBuckets LightHistogram

set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

def body (pHistogram pBuckets : ℕ) : Stmt :=
  (Stmt.seq (
  .call pHistogram [v 0,v 1,v 5,v 6] 7 ) (
  .call pBuckets [v 0,v 1,v 2,v 3,v 4,v 5,v 6] 7
))

def time (N M : ℕ) : ℕ := histogramTime N M+LightSourceBucketFromHistogram.time N M+50

structure Procs (P : Program) (pMain : ℕ) where
  pHistogram : ℕ
  pFill : ℕ
  pBuckets : ℕ
  histogram : P[pHistogram]? = some (histogramBody pFill)
  fill : P[pFill]? = some fillBody
  buckets : LightSourceBucketFromHistogram.Procs P pBuckets
  main : P[pMain]? = some (body pHistogram pBuckets)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem Procs.meets {pMain : ℕ} (C : Procs P pMain)
    {μ : ℕ → ℤ} {keys hist offsets cursor flat N M : ℕ} (key : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+1 < lim.depth)
    (hkeys : keys+N ≤ offsets) (hhist : hist+M ≤ offsets)
    (hsep : Apart keys N hist M)
    (hoffsets : offsets+M+1 ≤ cursor) (hcursor : cursor+M ≤ flat)
    (hspace : flat+N ≤ lim.space)
    (hkey : ∀ i < N, key i < M)
    (hread : ∀ i < N, μ (keys+i) = (key i : ℤ)) :
    Meets lim P pMain d [keys,hist,offsets,cursor,flat,N,M] μ (time N M)
      (fun _ ν => Stored ν key N M offsets flat ∧
        (∀ r < M, ν (hist+r) = (count key r N : ℤ)) ∧
        Kept μ ν hist ∧ SameOutside μ ν hist (flat+N-hist)) := by
  apply Meets.of_body C.main
  unfold body time
  have hh := histogram_meets (d := d+1) C.histogram C.fill (μ := μ)
    (src := keys) (dst := hist) (n := N) (p := M) key
    hw (by omega) (by omega) (by omega) hsep hread hkey
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hh _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hh ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, histogramTime, countTime, LightSourceBucketFromHistogram.time, LightSourceBucketOffsets.time, LightSourceBucketScatter.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [histogramTime, countTime, LightSourceBucketFromHistogram.time, LightSourceBucketOffsets.time, LightSourceBucketScatter.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, histogramTime, countTime, LightSourceBucketFromHistogram.time, LightSourceBucketOffsets.time, LightSourceBucketScatter.time] <;> omega)
      on_goal -1 => (rintro r ν₁ ⟨counts,kept₁⟩; try with_unfolding_none refine Ends.skip ?_))
  have hr : ∀ i < N, ν₁ (keys+i) = (key i : ℤ) := by
    intro i hi
    exact (kept₁ _ (by omega)).trans (hread i hi)
  have hb := C.buckets.meets (d := d+1) (μ := ν₁) (keys := keys) (hist := hist)
    (offsets := offsets) (cursor := cursor) (flat := flat) (N := N) (M := M)
    key hw (by omega) hkeys hhist hoffsets hcursor hspace hkey hr counts
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hb _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hb ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, histogramTime, countTime, LightSourceBucketFromHistogram.time, LightSourceBucketOffsets.time, LightSourceBucketScatter.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [histogramTime, countTime, LightSourceBucketFromHistogram.time, LightSourceBucketOffsets.time, LightSourceBucketScatter.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, histogramTime, countTime, LightSourceBucketFromHistogram.time, LightSourceBucketOffsets.time, LightSourceBucketScatter.time] <;> omega)
      on_goal -1 => (rintro r ν₂ ⟨stored,kept₂,same₂⟩; try with_unfolding_none refine Ends.skip ?_))
  refine ⟨stored,?_,?_,?_⟩
  · intro r hr
    exact (kept₂ _ (by omega)).trans (counts r hr)
  · intro a ha
    exact (kept₂ a (by omega)).trans (kept₁ a (Or.inl ha))
  · intro a ha
    exact (same₂ a (by omega)).trans (kept₁ a (by omega))

def program : Program :=
  [body 1 3,histogramBody 2,fillBody,LightSourceBucketFromHistogram.body 4 5,
    LightSourceBucketOffsets.body,LightSourceBucketScatter.body]

def programProcs : Procs program 0 := ⟨1,2,3,rfl,rfl,⟨4,5,rfl,rfl,rfl⟩,rfl⟩

theorem program_length : program.length = 6 := rfl

theorem time_bound (N M : ℕ) : time N M ≤ 300*(N+M+1) := by
  unfold time histogramTime countTime fillTime LightSourceBucketFromHistogram.time
    LightSourceBucketOffsets.time LightSourceBucketScatter.time
  omega

end ThreeSum.LightSourceBucketBuild
end

section
/-! unit: Submission.ThreeSum.LightSourceBucketSetup (from Submission/Submission/ThreeSum/LightSourceBucketSetup.lean) -/

/-!
# Packed generic residue buckets from four scalar arguments

Only the code-array base, item count, positive residue count, and free pointer are
supplied. The program computes every histogram/offset/cursor/index address
and returns the next free address. Its exact fibers serve both source
reporting and the wanted-record residue join.
-/

namespace ThreeSum.LightSourceBucketSetup

open Light SourceBuckets LightHistogram

set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

def hist (base : ℕ) : ℕ := base
def offsets (base M : ℕ) : ℕ := base+M
def cursor (base M : ℕ) : ℕ := base+2*M+1
def flat (base M : ℕ) : ℕ := base+3*M+1
def next (base N M : ℕ) : ℕ := base+3*M+1+N

def body (pBuild : ℕ) : Stmt :=
  (Stmt.seq (
  .set 4 ((Expr.op Op.add (v 3 ) ( v 2))) ) (Stmt.seq (
  .set 5 ((Expr.op Op.add (Expr.op Op.add (v 3 ) ( (Expr.op Op.mul (k 2 ) ( v 2)) )) ( k 1))) ) (Stmt.seq (
  .set 6 ((Expr.op Op.add (Expr.op Op.add (v 3 ) ( (Expr.op Op.mul (k 3 ) ( v 2)) )) ( k 1))) ) (Stmt.seq (
  .set 7 ((Expr.op Op.add (v 6 ) ( v 1))) ) (Stmt.seq (
  .call pBuild [v 0,v 3,v 4,v 5,v 6,v 1,v 2] 8 ) (
  .set 0 (v 7)
))))))

def time (N M : ℕ) : ℕ := LightSourceBucketBuild.time N M+200

structure Procs (P : Program) (pMain : ℕ) where
  pBuild : ℕ
  build : LightSourceBucketBuild.Procs P pBuild
  main : P[pMain]? = some (body pBuild)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem Procs.meets {pMain : ℕ} (C : Procs P pMain)
    {μ : ℕ → ℤ} {keys N M base : ℕ} (key : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+2 < lim.depth) (hM : 0 < M)
    (hkeys : keys+N ≤ base) (hspace : next base N M ≤ lim.space)
    (hkey : ∀ i < N, key i < M) (hread : ∀ i < N, μ (keys+i) = (key i : ℤ)) :
    Meets lim P pMain d [keys,N,M,base] μ (time N M)
      (fun r ν => r = (next base N M : ℤ) ∧
        Stored ν key N M (offsets base M) (flat base M) ∧
        (∀ j < M, ν (hist base+j) = (count key j N : ℤ)) ∧ Kept μ ν base) := by
  have hspace' : base+3*M+1+N ≤ lim.space := hspace
  have htwo : (2*(M : ℤ)) ≤ lim.word :=
    (by exact_mod_cast (show 2*M ≤ lim.space by omega) : (2*(M : ℤ)) ≤ lim.space).trans hw
  have hthree : (3*(M : ℤ)) ≤ lim.word :=
    (by exact_mod_cast (show 3*M ≤ lim.space by omega) : (3*(M : ℤ)) ≤ lim.space).trans hw
  apply Meets.of_body C.main
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (offsets base M : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, offsets, ]; first | omega | (ring_nf; omega)) | omega | (simp [offsets] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, offsets] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (cursor base M : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cursor, ]; first | omega | (ring_nf; omega)) | omega | (simp [cursor] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, cursor] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (flat base M : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, flat, ]; first | omega | (ring_nf; omega)) | omega | (simp [flat] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, flat] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (next base N M : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, next, flat, ]; first | omega | (ring_nf; omega)) | omega | (simp [next, flat] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, next, flat] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  have hb := C.build.meets (d := d+1) (μ := μ) (keys := keys) (hist := hist base)
    (offsets := offsets base M) (cursor := cursor base M) (flat := flat base M)
    (N := N) (M := M) key hw (by omega) (by unfold offsets; omega)
    (by unfold hist offsets; omega) (Or.inl hkeys) (by unfold offsets cursor; omega)
    (by unfold cursor flat; omega) hspace hkey hread
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hb _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hb ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightSourceBucketBuild.time, hist, offsets, cursor, flat, next, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightSourceBucketBuild.time, hist, offsets, cursor, flat, next] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightSourceBucketBuild.time, hist, offsets, cursor, flat, next] <;> omega)
      on_goal -1 => (rintro r ν ⟨stored,counts,kept,_⟩; try with_unfolding_none refine Ends.skip ?_))
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (next base N M : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, next, ]; first | omega | (ring_nf; omega)) | omega | (simp [next] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, next] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  exact ⟨rfl,stored,counts,kept⟩

def program : Program :=
  [body 1,LightSourceBucketBuild.body 2 4,histogramBody 3,fillBody,
    LightSourceBucketFromHistogram.body 5 6,LightSourceBucketOffsets.body,LightSourceBucketScatter.body]

def programProcs : Procs program 0 :=
  ⟨1,⟨2,3,4,rfl,rfl,⟨5,6,rfl,rfl,rfl⟩,rfl⟩,rfl⟩

theorem program_length : program.length = 7 := rfl

theorem time_bound (N M : ℕ) : time N M ≤ 500*(N+M+1) := by
  have hb := LightSourceBucketBuild.time_bound N M
  unfold time
  omega

end ThreeSum.LightSourceBucketSetup
end

section
/-! unit: Submission.ThreeSum.LightWantedSetup (from Submission/Submission/ThreeSum/LightWantedSetup.lean) -/

/-!
# Original signed arrays to an actual shifted wanted-pair array

The closed host computes all residue and bucket addresses, runs both signed
scans, builds the right fibers, and executes the output-sensitive join. Four
header cells retain the pair count, pair-array address, next free address and
the actual shift. No residue array, histogram or matching list is supplied.
-/

namespace ThreeSum.LightWantedSetup

open Light WantedResidueKeys

set_option maxHeartbeats 2200000
set_option maxRecDepth 10000

def leftCodes (free : ℕ) : ℕ := free+4
def rightCodes (free NL : ℕ) : ℕ := leftCodes free+NL
def bucketBase (free NL NR : ℕ) : ℕ := rightCodes free NL+NR
def pairBase (free NL NR M : ℕ) : ℕ :=
  LightSourceBucketSetup.next (bucketBase free NL NR) NR M

/-- Left/right signed arrays, lengths, modulus, shift, and free address. -/
def body (pResidues pBuckets pJoin : ℕ) : Stmt :=
  (Stmt.seq (
  .set 7 ((Expr.op Op.add (v 6 ) ( k 4))) ) (Stmt.seq (
  .set 8 ((Expr.op Op.add (v 7 ) ( v 2))) ) (Stmt.seq (
  .set 9 ((Expr.op Op.add (v 8 ) ( v 3))) ) (Stmt.seq (
  .set 10 ((Expr.op Op.add (v 9 ) ( v 4))) ) (Stmt.seq (
  .set 11 ((Expr.op Op.add (Expr.op Op.add (v 9 ) ( (Expr.op Op.mul (k 3 ) ( v 4)) )) ( k 1))) ) (Stmt.seq (
  .set 12 ((Expr.op Op.add (v 11 ) ( v 3))) ) (Stmt.seq (
  .call pResidues [v 0,v 7,v 2,v 4,v 4,v 12,v 5] 13 ) (Stmt.seq (
  .call pResidues [v 1,v 8,v 3,v 4,v 4,v 12,k 0] 13 ) (Stmt.seq (
  .call pBuckets [v 8,v 3,v 4,v 9] 13 ) (Stmt.seq (
  .call pJoin [v 7,v 10,v 11,v 2,v 3,v 4,v 12] 14 ) (Stmt.seq (
  .store (v 6) (v 14) ) (Stmt.seq (
  .store ((Expr.op Op.add (v 6 ) ( k 1))) (v 12) ) (Stmt.seq (
  .store ((Expr.op Op.add (v 6 ) ( k 2))) ((Expr.op Op.add (v 12 ) ( (Expr.op Op.mul (k 2 ) ( v 14))))) ) (Stmt.seq (
  .store ((Expr.op Op.add (v 6 ) ( k 3))) (v 5) ) (
  .set 0 (v 6)
)))))))))))))))

def bucketProgram : Program := ReportingHostRelocation.program
  LightSourceResidues.program LightSourceBucketSetup.program

def joinedProgram : Program := ReportingHostRelocation.program
  bucketProgram LightWantedJoin.program

def program : Program := joinedProgram ++ [body 0 2 9]

theorem program_length : program.length=12 := rfl

def time (M : ℕ) (left right : ℕ → ℤ) (NL NR U D : ℕ) (shift : ℤ) : ℕ :=
  LightSourceResidues.time NL M U D+LightSourceResidues.time NR M U D+
    LightSourceBucketSetup.time NR M+
    LightWantedJoin.time (fun i => code M shift (left i)) (fun j => code M 0 (right j)) NR NL+500

def space (free M : ℕ) (left right : ℕ → ℤ) (NL NR U D : ℕ) (shift : ℤ) : ℕ :=
  max (LightSourceResidues.space (pairBase free NL NR M) M U D)
    (pairBase free NL NR M+2*total M left right NL NR shift)

def Output (ν : ℕ → ℤ) (free M : ℕ) (left right : ℕ → ℤ) (NL NR : ℕ) (shift : ℤ) : Prop :=
  ν free=(total M left right NL NR shift : ℤ) ∧
  ν (free+1)=(pairBase free NL NR M : ℤ) ∧
  ν (free+2)=((pairBase free NL NR M+2*total M left right NL NR shift : ℕ) : ℤ) ∧
  ν (free+3)=shift ∧
  ∃ ps : List (ℕ × ℕ), ps.length=total M left right NL NR shift ∧ ps.Nodup ∧
    (∀ i j, (i,j) ∈ ps ↔ i < NL ∧ j < NR ∧ (M : ℤ) ∣ left i+shift-right j) ∧
    Seg ν (pairBase free NL NR M) (WantedPairs.cells ps)

variable {lim : Limits}

theorem program_meets {μ : ℕ → ℤ} {a b NL NR M free U D d : ℕ} {shift : ℤ}
    (left right : ℕ → ℤ) (hw : (lim.space : ℤ) ≤ lim.word) (hM : 0 < M)
    (ha : a+NL ≤ free) (hb : b+NR ≤ free)
    (hspace : space free M left right NL NR U D shift ≤ lim.space)
    (hword : (LightSourceResidues.word M M U D : ℤ) ≤ lim.word)
    (hshift : |shift| ≤ (D : ℤ)) (hd : d+NL+5 ≤ lim.depth)
    (hleft : ∀ i < NL, μ (a+i)=left i) (hright : ∀ j < NR, μ (b+j)=right j)
    (hvaluesL : ∀ i < NL, |left i| ≤ (U : ℤ))
    (hvaluesR : ∀ j < NR, |right j| ≤ (U : ℤ)) :
    Meets lim program 11 d [a,b,NL,NR,M,shift,free] μ (time M left right NL NR U D shift)
      (fun r ν => r=(free : ℤ) ∧ Output ν free M left right NL NR shift ∧ Kept μ ν free) := by
  let lc := leftCodes free
  let rc := rightCodes free NL
  let bb := bucketBase free NL NR
  let off := LightSourceBucketSetup.offsets bb M
  let flat := LightSourceBucketSetup.flat bb M
  let dst := pairBase free NL NR M
  let lkey := fun i => code M shift (left i)
  let rkey := fun j => code M 0 (right j)
  have hjoinTime : LightWantedJoin.time lkey rkey NR NL=
      LightWantedJoin.time (fun i => code M shift (left i)) (fun j => code M 0 (right j)) NR NL := rfl
  have hscanSpace : LightSourceResidues.space dst M U D ≤ lim.space :=
    (le_max_left _ _).trans hspace
  have hpairSpace : dst+2*total M left right NL NR shift ≤ lim.space :=
    (le_max_right _ _).trans hspace
  have hdst : dst=free+4+NL+NR+3*M+1+NR := rfl
  have hlc : lc=free+4 := rfl
  have hrc : rc=free+4+NL := rfl
  have hbb : bb=free+4+NL+NR := rfl
  have hoff : off=bb+M := rfl
  have hflat : flat=bb+3*M+1 := rfl
  have h3M : (3*(M : ℤ)) ≤ lim.word :=
    (by exact_mod_cast (show 3*M ≤ lim.space by omega) : (3*(M : ℤ)) ≤ lim.space).trans hw
  have hDWord : (D : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (by unfold LightSourceResidues.word; omega)).trans hword
  have hlkey : ∀ i < NL, lkey i < M := fun _ _ => code_lt hM _ _
  have hrkey : ∀ j < NR, rkey j < M := fun _ _ => code_lt hM _ _
  apply Meets.of_body (p := 11) (by rfl : program[11]? = some (body 0 2 9))
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (lc : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, lc, leftCodes, ]; first | omega | (ring_nf; omega)) | omega | (simp [lc, leftCodes] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, lc, leftCodes] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (rc : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, rc, rightCodes, lc, ]; first | omega | (ring_nf; omega)) | omega | (simp [rc, rightCodes, lc] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, rc, rightCodes, lc] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (bb : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, bb, bucketBase, rc, ]; first | omega | (ring_nf; omega)) | omega | (simp [bb, bucketBase, rc] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, bb, bucketBase, rc] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (off : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, off, LightSourceBucketSetup.offsets, ]; first | omega | (ring_nf; omega)) | omega | (simp [off, LightSourceBucketSetup.offsets] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, off, LightSourceBucketSetup.offsets] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (flat : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, flat, LightSourceBucketSetup.flat, ]; first | omega | (ring_nf; omega)) | omega | (simp [flat, LightSourceBucketSetup.flat] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, flat, LightSourceBucketSetup.flat] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (dst : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, dst, pairBase, LightSourceBucketSetup.next, flat, ]; first | omega | (ring_nf; omega)) | omega | (simp [dst, pairBase, LightSourceBucketSetup.next, flat] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, dst, pairBase, LightSourceBucketSetup.next, flat] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  have hsL := (((LightSourceResidues.program_meets (d := d+1) (μ := μ)
    (src := a) (dst := lc) (n := NL) (p := M) (m := M) (work := dst)
    (U := U) (D := D) (shift := shift) hw (by omega) hM hM (by omega) (by omega)
    hscanSpace (Or.inl (by omega)) hshift hword
    (fun i hi => by rw [hleft i hi]; exact hvaluesL i hi)).append
      (LightSourceBucketSetup.program.map (ReportingHostRelocation.relocate 2))).append
      (LightWantedJoin.program.map (ReportingHostRelocation.relocate 9))).append [body 0 2 9]
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hsL _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hsL ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, code, ]; first | omega | (ring_nf; omega)) | omega | (simp [code] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, code] <;> omega)
      on_goal -1 => (rintro _ μ₁ ⟨hcodesL,hkeepL⟩; try with_unfolding_none refine Ends.skip ?_))
  have hreadL (i : ℕ) (hi : i < NL) : μ₁ (lc+i)=(lkey i : ℤ) := by
    rw [hcodesL i hi,hleft i hi]
    rfl
  have hsR := (((LightSourceResidues.program_meets (d := d+1) (μ := μ₁)
    (src := b) (dst := rc) (n := NR) (p := M) (m := M) (work := dst)
    (U := U) (D := D) (shift := 0) hw (by omega) hM hM (by omega) (by omega)
    hscanSpace (Or.inl (by omega)) (by simp) hword
    (fun j hj => by rw [hkeepL _ ⟨by omega,Or.inl (by omega)⟩,hright j hj]; exact hvaluesR j hj)).append
      (LightSourceBucketSetup.program.map (ReportingHostRelocation.relocate 2))).append
      (LightWantedJoin.program.map (ReportingHostRelocation.relocate 9))).append [body 0 2 9]
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hsR _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hsR ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, code, ]; first | omega | (ring_nf; omega)) | omega | (simp [code] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, code] <;> omega)
      on_goal -1 => (rintro _ μ₂ ⟨hcodesR,hkeepR⟩; try with_unfolding_none refine Ends.skip ?_))
  have hreadR (j : ℕ) (hj : j < NR) : μ₂ (rc+j)=(rkey j : ℤ) := by
    rw [hcodesR j hj,hkeepL _ ⟨by omega,Or.inl (by omega)⟩,hright j hj]
    rfl
  have hleft₂ (i : ℕ) (hi : i < NL) : μ₂ (lc+i)=(lkey i : ℤ) :=
    (hkeepR _ ⟨by omega,Or.inl (by omega)⟩).trans (hreadL i hi)
  have hbuckets := ((ReportingHostRelocation.meets
    (LightSourceBucketSetup.programProcs.meets (d := d+1) (μ := μ₂)
      (keys := rc) (N := NR) (M := M) (base := bb) rkey hw (by omega) hM
      (by omega) (by change dst ≤ lim.space; omega) hrkey hreadR)
    LightSourceResidues.program).append
      (LightWantedJoin.program.map (ReportingHostRelocation.relocate 9))).append [body 0 2 9]
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hbuckets _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hbuckets ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightSourceBucketSetup.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightSourceBucketSetup.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightSourceBucketSetup.time] <;> omega)
      on_goal -1 => (rintro next μ₃ ⟨hnext,H,hcounts,hkeepB⟩; try with_unfolding_none refine Ends.skip ?_))
  have hleft₃ (i : ℕ) (hi : i < NL) : μ₃ (lc+i)=(lkey i : ℤ) :=
    (hkeepB _ (by omega)).trans (hleft₂ i hi)
  have hj := (ReportingHostRelocation.meets
    (LightWantedJoin.program_meets (d := d+1) (μ := μ₃) (keys := lc)
      (offsets := off) (flat := flat) (NR := NR) (M := M) (dst := dst) (n := NL)
      lkey rkey hrkey hw (by omega) (by omega) (by omega) hpairSpace (by omega)
      hlkey hleft₃ H) bucketProgram).append [body 0 2 9]
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hj _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hj ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, lkey, rkey, code, ]; first | omega | (ring_nf; omega)) | omega | (simp [lkey, rkey, code] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, lkey, rkey, code] <;> omega)
      on_goal -1 => (rintro matchCount μ₄ ⟨hmatch,hpairs,hkeepJ⟩; try with_unfolding_none refine Ends.skip ?_))
  have hmatchTotal : matchCount=(total M left right NL NR shift : ℤ) := hmatch
  have htwoWord : (2*(total M left right NL NR shift : ℤ)) ≤ lim.word :=
    (by exact_mod_cast (show 2*total M left right NL NR shift ≤ lim.space by omega) :
      (2*(total M left right NL NR shift : ℤ)) ≤ lim.space).trans hw
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen free (total M left right NL NR shift : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hmatchTotal, ]; first | omega | (ring_nf; omega)) | omega | (simp [hmatchTotal] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hmatchTotal] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (free+1) (dst : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (free+2) (dst+2*total M left right NL NR shift : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hmatchTotal, ]; first | omega | (ring_nf; omega)) | omega | (simp [hmatchTotal] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hmatchTotal] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (free+3) shift ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (free : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine ⟨rfl,?_,?_⟩
  · refine ⟨?_,?_,?_,?_,WantedPairs.pairs μ₃ off flat lkey NL,?_,?_,?_,?_⟩
    · simp
    · simp [dst]
    · simp [dst]
    · simp
    · exact WantedPairs.pairs_length H NL hlkey
    · exact WantedPairs.pairs_nodup H hlkey hrkey
    · intro i j
      rw [WantedPairs.mem_pairs H hlkey hrkey]
      simp only [lkey,rkey,code_eq_iff hM]
    · intro i hi
      change Function.update (Function.update (Function.update (Function.update μ₄ free _)
        (free+1) _) (free+2) _) (free+3) _ (dst+i)=_
      rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega),
        Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
      exact hpairs i hi
  · intro i hi
    change Function.update (Function.update (Function.update (Function.update μ₄ free _)
      (free+1) _) (free+2) _) (free+3) _ i=μ i
    rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega),
      Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
    rw [hkeepJ _ (by omega),hkeepB _ (by omega),
      hkeepR _ ⟨by omega,Or.inl (by omega)⟩,hkeepL _ ⟨by omega,Or.inl (by omega)⟩]

theorem time_bound (M : ℕ) (left right : ℕ → ℤ) (NL NR U D : ℕ) (shift : ℤ) :
    time M left right NL NR U D shift ≤
      2000*(NL+NR+M+total M left right NL NR shift+1)*
        (Nat.log 2 (U+1)+Nat.log 2 (M+D+1)+1) := by
  have hL := LightSourceResidues.time_bound NL M U D
  have hR := LightSourceResidues.time_bound NR M U D
  have hB := LightSourceBucketSetup.time_bound NR M
  have hJ := LightWantedJoin.time_bound (fun i => code M shift (left i))
    (fun j => code M 0 (right j)) NR NL
  change LightWantedJoin.time _ _ NR NL ≤ 400*(NL+total M left right NL NR shift+1) at hJ
  unfold time
  nlinarith

end ThreeSum.LightWantedSetup
end

section
/-! unit: Submission.ThreeSum.LightBalancedWanted (from Submission/Submission/ThreeSum/LightBalancedWanted.lean) -/

/-!
# Executable balancing followed by the complete wanted-pair join

The host chooses the common shift from the two original signed arrays and
then builds every matching original-position pair. The returned count obeys
the exact incidence mean bound. The offset and the residue/bucket inputs are
computed by the closed program, with the same duplicate multiplicities.
-/

namespace ThreeSum.LightBalancedWanted

open Light WantedResidueKeys

set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

/-- Two original signed arrays, their lengths, modulus, and free address. -/
def body (pOffset pWanted : ℕ) : Stmt :=
  (Stmt.seq (
  .set 6 ((Expr.op Op.add (v 2 ) ( v 3))) ) (Stmt.seq (
  .call pOffset [v 0,v 1,v 2,v 3,v 4,v 6,v 5] 7 ) (
  .call pWanted [v 0,v 1,v 2,v 3,v 4,v 7,v 5] 0
)))

def program : Program := ReportingHostRelocation.program
  LightOriginalOffset.program LightWantedSetup.program ++ [body 0 24]

theorem program_length : program.length=26 := rfl

def time (M : ℕ) [NeZero M] (left right : ℕ → ℤ) (NL NR U : ℕ) : ℕ :=
  LightOriginalOffset.time M NL NR U+
    LightWantedSetup.time M left right NL NR U M
      (LightOriginalOffset.selected M left right NL NR)+100

def space (free M : ℕ) [NeZero M] (left right : ℕ → ℤ) (NL NR U : ℕ) : ℕ :=
  max (LightOriginalOffset.space free M (NL+NR) U)
    (LightWantedSetup.space free M left right NL NR U M
      (LightOriginalOffset.selected M left right NL NR))

def word (M NL NR U : ℕ) : ℕ :=
  max (LightOriginalOffset.word M (NL+NR) U) (LightSourceResidues.word M M U M)

variable {lim : Limits}

theorem program_meets {μ : ℕ → ℤ} {a b NL NR M free U d : ℕ} [NeZero M]
    (left right : ℕ → ℤ) (hw : (lim.space : ℤ) ≤ lim.word)
    (ha : a+NL ≤ free) (hb : b+NR ≤ free)
    (hspace : space free M left right NL NR U ≤ lim.space)
    (hword : (word M NL NR U : ℤ) ≤ lim.word)
    (hd : d+Nat.clog 2 M+NL+6 ≤ lim.depth)
    (hleft : ∀ i < NL, μ (a+i)=left i) (hright : ∀ j < NR, μ (b+j)=right j)
    (hvaluesL : ∀ i < NL, |left i| ≤ (U : ℤ))
    (hvaluesR : ∀ j < NR, |right j| ≤ (U : ℤ)) :
    Meets lim program 25 d [a,b,NL,NR,M,free] μ (time M left right NL NR U)
      (fun r ν => r=(free : ℤ) ∧
        LightWantedSetup.Output ν free M left right NL NR
          (LightOriginalOffset.selected M left right NL NR) ∧
        M*(ν free).toNat ≤ NL*NR ∧ Kept μ ν free) := by
  let shift := LightOriginalOffset.selected M left right NL NR
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hshift : shift < M := LightOriginalOffset.selected_lt ..
  have hshiftAbs : |(shift : ℤ)| ≤ (M : ℤ) := by
    rw [Int.abs_natCast]
    exact Int.ofNat_le.mpr (by omega)
  have hoffSpace : LightOriginalOffset.space free M (NL+NR) U ≤ lim.space :=
    (le_max_left _ _).trans hspace
  have hwantedSpace : LightWantedSetup.space free M left right NL NR U M shift ≤ lim.space :=
    (le_max_right _ _).trans hspace
  have hoffWord : (LightOriginalOffset.word M (NL+NR) U : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (le_max_left _ _)).trans hword
  have hwantedWord : (LightSourceResidues.word M M U M : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (le_max_right _ _)).trans hword
  have hNWord : ((NL+NR : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (by unfold LightOriginalOffset.space at hoffSpace; omega)).trans hw
  have hselected : LightOriginalOffset.selected M (fun i => μ (a+i)) (fun j => μ (b+j)) NL NR=shift :=
    selected_congr hleft hright
  apply Meets.of_body (p := 25) (by rfl : program[25]? = some (body 0 24))
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (NL+NR : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  have ho := ((LightOriginalOffset.program_meets (d := d+1) (μ := μ)
    (a := a) (b := b) (nLeft := NL) (nRight := NR) (p := M) (N := NL+NR)
    (free := free) (U := U) hw ha hb (by omega) (by omega) hoffSpace hoffWord (by omega)
    (fun i hi => by rw [hleft i hi]; exact hvaluesL i hi)
    (fun j hj => by rw [hright j hj]; exact hvaluesR j hj)).append
      (LightWantedSetup.program.map (ReportingHostRelocation.relocate 13))).append [body 0 24]
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (ho _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen ho ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro chosen μ₁ ⟨hchosen,hkeepO⟩; try with_unfolding_none refine Ends.skip ?_))
  have hchosenShift : chosen=(shift : ℤ) := hchosen.trans (congrArg Nat.cast hselected)
  have hs := (ReportingHostRelocation.meets
    (LightWantedSetup.program_meets (d := d+1) (μ := μ₁) (a := a) (b := b)
      (NL := NL) (NR := NR) (M := M) (free := free) (U := U) (D := M) (shift := shift)
      left right hw hM ha hb hwantedSpace hwantedWord hshiftAbs (by omega)
      (fun i hi => (hkeepO _ (by omega)).trans (hleft i hi))
      (fun j hj => (hkeepO _ (by omega)).trans (hright j hj)) hvaluesL hvaluesR)
    LightOriginalOffset.program).append [body 0 24]
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hs _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hs ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hchosenShift, shift, ]; first | omega | (ring_nf; omega)) | omega | (simp [hchosenShift, shift] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hchosenShift, shift] <;> omega)
      on_goal -1 => (rintro result ν ⟨hresult,houtput,hkeepS⟩; try with_unfolding_none refine Ends.skip ?_))
  refine ⟨hresult,houtput,?_,?_⟩
  · change M*(ν free).toNat ≤ NL*NR
    rw [houtput.1,Int.toNat_natCast]
    exact selected_total_bound M left right NL NR
  · intro i hi
    exact (hkeepS i hi).trans (hkeepO i hi)

theorem total_le_div (M : ℕ) [NeZero M] (left right : ℕ → ℤ) (NL NR : ℕ) :
    total M left right NL NR (LightOriginalOffset.selected M left right NL NR) ≤ NL*NR/M := by
  apply (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero (NeZero.ne M))).mpr
  simpa only [Nat.mul_comm] using selected_total_bound M left right NL NR

theorem time_bound (M : ℕ) [NeZero M] (left right : ℕ → ℤ) (NL NR U : ℕ) :
    time M left right NL NR U ≤ LightOriginalOffset.time M NL NR U+
      2000*(NL+NR+M+NL*NR/M+1)*(Nat.log 2 (U+1)+Nat.log 2 (M+M+1)+1)+100 := by
  have hh := LightWantedSetup.time_bound M left right NL NR U M
    (LightOriginalOffset.selected M left right NL NR)
  have hc := total_le_div M left right NL NR
  calc
    time M left right NL NR U ≤ LightOriginalOffset.time M NL NR U+
      2000*(NL+NR+M+total M left right NL NR (LightOriginalOffset.selected M left right NL NR)+1)*
        (Nat.log 2 (U+1)+Nat.log 2 (M+M+1)+1)+100 := by unfold time; omega
    _ ≤ _ := by gcongr

end ThreeSum.LightBalancedWanted
end

section
/-! unit: Submission.ThreeSum.LightGuardedWanted (from Submission/Submission/ThreeSum/LightGuardedWanted.lean) -/

/-!
# Actual cover construction, lifted A keys, and balanced wanted records

This closed program runs the local-cover initializer and global key product,
constructs all three lifts of the supplied A incidences, selects the common
offset, and emits precisely the matching position pairs. Every dimension and
output address is read or computed. The retained cover, layers and coefficient
tables are available to the source-bank and output-decoding phases afterwards.
-/

namespace ThreeSum.LightGuardedWanted

open Light GlobalEncoding GlobalKeyEnumeration LocalCoverBounds

set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

def left (P : ℕ) (xs : List ℤ) : ℕ → ℤ := fun i => (RawAKeyLists.keys P xs).getD i 0
def right (h J : ℕ) : ℕ → ℤ := fun j => (globalKeys h J).getD j 0
def totalKeys (h J : ℕ) : ℕ := LightGlobalKeys.localCount h^J
def keyBound (P h J : ℕ) : ℕ := 2*P+(512*h*localPrime h)*(localPrime h+1)^J
def wantedFree (free h J n : ℕ) : ℕ := LightCoverKeyData.keyEnd free h J+3*n

/-- h, block count, A-incidence array and length, arithmetic modulus,
guarded modulus, and first free address. -/
def body (pCover pLifts pWanted : ℕ) : Stmt :=
  (Stmt.seq (
  .call pCover [v 0,v 1,v 6] 7 ) (Stmt.seq (
  .set 8 (M (v 7)) ) (Stmt.seq (
  .set 9 ((Expr.op Op.add (v 7 ) ( k 1))) ) (Stmt.seq (
  .set 10 ((Expr.op Op.add (v 9 ) ( v 8))) ) (Stmt.seq (
  .set 11 ((Expr.op Op.mul (k 3 ) ( v 3))) ) (Stmt.seq (
  .set 12 ((Expr.op Op.add (v 10 ) ( v 11))) ) (Stmt.seq (
  .call pLifts [v 2,v 3,v 4,v 10] 13 ) (
  .call pWanted [v 10,v 9,v 11,v 8,v 5,v 12] 0
))))))))

def liftProgram : Program := ReportingHostRelocation.program LightCoverKeys.program LightRawAKeys.program
def program : Program := ReportingHostRelocation.program liftProgram LightBalancedWanted.program ++
  [body 67 68 97]

theorem program_length : program.length=99 := rfl

def time (P M h J U : ℕ) [NeZero M] (xs : List ℤ) : ℕ :=
  LightCoverKeys.time h J+LightRawAKeys.time xs.length U+
    LightBalancedWanted.time M (left P xs) (right h J) (3*xs.length) (totalKeys h J)
      (keyBound P h J)+300

def space (free P M h J U : ℕ) [NeZero M] (xs : List ℤ) : ℕ :=
  max (LightCoverKeys.space free h J)
    (max (LightRawAKeys.space (LightCoverKeyData.keyEnd free h J) xs.length U)
      (LightBalancedWanted.space (wantedFree free h J xs.length) M (left P xs) (right h J)
        (3*xs.length) (totalKeys h J) (keyBound P h J)))

def word (P M h J U n : ℕ) : ℕ :=
  max (LightCoverKeys.word h J) (max (LightRawAKeys.word P U)
    (LightBalancedWanted.word M (3*n) (totalKeys h J) (keyBound P h J)))

theorem selected_eq (P M h J : ℕ) [NeZero M] (xs : List ℤ) :
    LightOriginalOffset.selected M (left P xs) (right h J) (3*xs.length) (totalKeys h J)=
      RawAKeyLists.selected M P xs h J := by
  unfold RawAKeyLists.selected GlobalKeyOffset.selected
  rw [RawAKeyLists.keys_length,LightCoverKeyData.global_length]
  rfl

theorem left_bound {P h J : ℕ} (hP : 0 < P) (xs : List ℤ) (i : ℕ) (hi : i < 3*xs.length) :
    |left P xs i| ≤ (keyBound P h J : ℤ) := by
  have hi' : i < (RawAKeyLists.keys P xs).length := by rwa [RawAKeyLists.keys_length]
  unfold left
  rw [List.getD_eq_getElem _ _ hi']
  have hh := RawAKeyLists.keys_bounded (by exact_mod_cast hP : (0 : ℤ) < P)
    xs _ (List.getElem_mem hi')
  have hb : 2*P ≤ keyBound P h J := by unfold keyBound; omega
  exact hh.trans (by exact_mod_cast hb)

theorem right_bound (h J P : ℕ) (j : ℕ) (hj : j < totalKeys h J) :
    |right h J j| ≤ (keyBound P h J : ℤ) := by
  have hj' : j < (globalKeys h J).length := by rwa [LightCoverKeyData.global_length]
  unfold right
  rw [List.getD_eq_getElem _ _ hj']
  have hh := globalKeys_bounded h J _ (List.getElem_mem hj')
  have hb : (512*h*localPrime h)*(localPrime h+1)^J ≤ keyBound P h J := by
    unfold keyBound
    omega
  exact hh.trans (Int.ofNat_le.mpr hb)

variable {lim : Limits}

theorem program_meets {μ : ℕ → ℤ} {a free P M h J U d : ℕ} [NeZero M] (xs : List ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hP : 0 < P) (ha : a+xs.length ≤ free)
    (hspace : space free P M h J U xs ≤ lim.space)
    (hword : (word P M h J U xs.length : ℤ) ≤ lim.word)
    (hd : d+512*h+J+Nat.clog 2 M+3*xs.length+12 ≤ lim.depth)
    (hread : Seg μ a xs) (hvalues : ∀ x ∈ xs, |x| ≤ (U : ℤ)) :
    Meets lim program 98 d [h,J,a,xs.length,P,M,free] μ (time P M h J U xs)
      (fun r ν => r=(wantedFree free h J xs.length : ℤ) ∧
        LightWantedSetup.Output ν (wantedFree free h J xs.length) M (left P xs) (right h J)
          (3*xs.length) (totalKeys h J) (RawAKeyLists.selected M P xs h J) ∧
        M*(ν (wantedFree free h J xs.length)).toNat ≤ 3*xs.length*totalKeys h J ∧
        LightCoverKeyData.Stored ν free h J ∧
        Seg ν (LightCoverKeyData.keyEnd free h J) (RawAKeyLists.keys P xs) ∧ Kept μ ν free) := by
  let keyHead := LightCoverKeys.keyHeader free h J
  let rawBase := LightCoverKeyData.keyEnd free h J
  let out := wantedFree free h J xs.length
  have hkeyEnd : rawBase=keyHead+1+totalKeys h J := rfl
  have hout : out=rawBase+3*xs.length := rfl
  have hcoverSpace : LightCoverKeys.space free h J ≤ lim.space :=
    (le_max_left _ _).trans hspace
  have hliftSpace : LightRawAKeys.space rawBase xs.length U ≤ lim.space :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hspace)
  have hwantedSpace : LightBalancedWanted.space out M (left P xs) (right h J)
      (3*xs.length) (totalKeys h J) (keyBound P h J) ≤ lim.space :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hspace)
  have hcoverWord : (LightCoverKeys.word h J : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (le_max_left _ _)).trans hword
  have hliftWord : (LightRawAKeys.word P U : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr ((le_max_left _ _).trans (le_max_right _ _))).trans hword
  have hwantedWord : (LightBalancedWanted.word M (3*xs.length) (totalKeys h J) (keyBound P h J) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr ((le_max_right _ _).trans (le_max_right _ _))).trans hword
  have hrawSpace : rawBase+3*xs.length+Nat.log 2 (U+1)+2 ≤ lim.space := hliftSpace
  have hfree : free ≤ rawBase := LightCoverKeyData.free_le_keyEnd free h J
  have htripleWord : (3*(xs.length : ℤ)) ≤ lim.word :=
    (by exact_mod_cast (show 3*xs.length ≤ lim.space by omega) :
      (3*(xs.length : ℤ)) ≤ lim.space).trans hw
  apply Meets.of_body (p := 98) (by rfl : program[98]? = some (body 67 68 97))
  unfold body time
  have hc := (((LightCoverKeyData.program_meets (d := d+1) (μ := μ) (h := h) (J := J)
    (free := free) hw (by omega) hcoverSpace hcoverWord).append
      (LightRawAKeys.program.map (ReportingHostRelocation.relocate 68))).append
      (LightBalancedWanted.program.map (ReportingHostRelocation.relocate 72))).append [body 67 68 97]
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hc ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro header μ₁ ⟨hheader,H,hkeepC⟩; try with_unfolding_none refine Ends.skip ?_))
  have hcount := H.count
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (totalKeys h J : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hheader, hcount, totalKeys, ]; first | omega | (ring_nf; omega)) | omega | (simp [hheader, hcount, totalKeys] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hheader, hcount, totalKeys] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (keyHead+1 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hheader, keyHead, ]; first | omega | (ring_nf; omega)) | omega | (simp [hheader, keyHead] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hheader, keyHead] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (rawBase : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hkeyEnd, ]; first | omega | (ring_nf; omega)) | omega | (simp [hkeyEnd] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hkeyEnd] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (3*xs.length : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (out : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hout, ]; first | omega | (ring_nf; omega)) | omega | (simp [hout] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hout] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  have hx₁ : Seg μ₁ a xs := by
    apply hread.congr
    intro i hi
    exact hkeepC _ (by omega)
  have hl := ((ReportingHostRelocation.meets
    (LightRawAKeys.program_meets (d := d+1) (μ := μ₁) (src := a) (free := rawBase)
      (p := P) (U := U) xs hw hP (by omega) hliftSpace hliftWord (by omega) hx₁ hvalues)
    LightCoverKeys.program).append
      (LightBalancedWanted.program.map (ReportingHostRelocation.relocate 72))).append [body 67 68 97]
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hl _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hl ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro rawHead μ₂ ⟨hrawHead,hraw,hkeepL⟩; try with_unfolding_none refine Ends.skip ?_))
  have hleft (i : ℕ) (hi : i < 3*xs.length) : μ₂ (rawBase+i)=left P xs i := by
    have hi' : i < (RawAKeyLists.keys P xs).length := by rwa [RawAKeyLists.keys_length]
    rw [left,List.getD_eq_getElem _ _ hi']
    exact hraw i hi'
  have hright (j : ℕ) (hj : j < totalKeys h J) : μ₂ (keyHead+1+j)=right h J j := by
    have hj' : j < (globalKeys h J).length := by rwa [LightCoverKeyData.global_length]
    rw [hkeepL _ (by omega),right,List.getD_eq_getElem _ _ hj']
    exact H.keys j hj'
  have hb := (ReportingHostRelocation.meets
    (LightBalancedWanted.program_meets (d := d+1) (μ := μ₂) (a := rawBase) (b := keyHead+1)
      (NL := 3*xs.length) (NR := totalKeys h J) (M := M) (free := out) (U := keyBound P h J)
      (left P xs) (right h J) hw (by omega) (by omega) hwantedSpace hwantedWord (by omega)
      hleft hright (left_bound hP xs) (right_bound h J P)) liftProgram).append [body 67 68 97]
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hb _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hb ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro result ν ⟨hresult,houtput,hbound,hkeepB⟩; try with_unfolding_none refine Ends.skip ?_))
  have hretain : Kept μ₁ ν rawBase := by
    intro i hi
    exact (hkeepB _ (by omega)).trans (hkeepL i hi)
  refine ⟨hresult,?_,hbound,H.of_kept hretain,?_,?_⟩
  · simpa only [selected_eq] using houtput
  · apply hraw.congr
    intro i hi
    rw [RawAKeyLists.keys_length] at hi
    exact hkeepB _ (by omega)
  · intro i hi
    exact (hretain i (by omega)).trans (hkeepC i hi)

end ThreeSum.LightGuardedWanted
end

section
/-! unit: Submission.ThreeSum.LightColorArray (from Submission/Submission/ThreeSum/LightColorArray.lean) -/

/-!
# Building the color of every original array position

The program constructs its own binary-power table and evaluates one selected
two-coordinate coloring on every index. No index-bit or coloring oracle is
part of the input. Memory outside the output colors and scratch is preserved.
-/

namespace ThreeSum.LightColorArray

open Light LightSubsetAddress

set_option maxHeartbeats 1200000

def body (pPowers pColor : ℕ) : Stmt :=
  (Stmt.seq (
  .call pPowers [v 9,(Expr.op Op.add (v 0 ) ( k 1)),k 2] 10 ) (
  .for 11 (v 1) (
    (Stmt.seq (
    .call pColor [v 0,v 11,v 2,v 3,v 4,v 5,v 6,v 7,v 9] 12 ) (
    .store ((Expr.op Op.add (v 8 ) ( v 11))) (v 12))))
))

def time (W n : ℕ) : ℕ := powTableTime (W+1)+n*(LightColorIndex.time W+100)+100

def Inv {W : ℕ} (μ : ℕ → ℤ) (p : Coloring.Parameter W)
    (n dst work : ℕ) (powRet : ℤ) (j : ℕ) (σ : State) : Prop :=
  ∃ (r : ℤ) (ν : ℕ → ℤ),
    σ = ⟨frame [W,n,p.1.1.val,p.1.2.val,(p.2 (false,false)).val,
      (p.2 (false,true)).val,(p.2 (true,false)).val,(p.2 (true,true)).val,
      dst,work,powRet,j,r],ν⟩ ∧
    (∀ i < j, ν (dst+i) = (LightColorIndex.color p i : ℤ)) ∧
    Powers ν work W ∧ KeptBut μ ν work dst n

variable {lim : Limits} {P : Program} {d : ℕ}

theorem meets {pMain pPowers pColor pErase W n dst work : ℕ}
    (hmain : P[pMain]? = some (body pPowers pColor))
    (hpowers : P[pPowers]? = some powTableBody)
    (hcolor : P[pColor]? = some (LightColorIndex.body pErase))
    (herase : P[pErase]? = some (LightMaskErase.body pErase))
    (μ : ℕ → ℤ) (p : Coloring.Parameter W)
    (hw : (lim.space : ℤ) ≤ lim.word) (hn : n ≤ 2^W)
    (hdst : dst+n ≤ work) (hspace : work+(W+1) ≤ lim.space)
    (hword : ((2^(W+1) : ℕ) : ℤ) ≤ lim.word) (hd : d+W+2 ≤ lim.depth) :
    Meets lim P pMain d [W,n,p.1.1.val,p.1.2.val,(p.2 (false,false)).val,
      (p.2 (false,true)).val,(p.2 (true,false)).val,(p.2 (true,true)).val,dst,work]
      μ (time W n) (fun _ ν =>
        (∀ i < n, ν (dst+i) = (LightColorIndex.color p i : ℤ)) ∧
        Powers ν work W ∧ KeptBut μ ν work dst n) := by
  have htwo : (2 : ℤ) ≤ lim.word := by
    have hh : 2^1 ≤ 2^(W+1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact (by exact_mod_cast hh : (2 : ℤ) ≤ ((2^(W+1) : ℕ) : ℤ)).trans hword
  apply Meets.of_body hmain
  unfold body time
  have hp := powTable_meets (d := d+1) (μ := μ) (dst := work) (L := W+1) (b := 2)
    hpowers hw hspace (by
      intro i hi
      exact (Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) hi)).trans hword)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hp _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hp ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightColorIndex.time, LightMaskErase.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightColorIndex.time, LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightColorIndex.time, LightMaskErase.time] <;> omega)
      on_goal -1 => (rintro powRet ν₀ ⟨pow,keep₀⟩; try with_unfolding_none refine Ends.skip ?_))
  have pow₀ : Powers ν₀ work W := powers_of_segment pow
  refine Ends.for (Inv μ p n dst work powRet) n (LightColorIndex.time W+90)
    ?start ?round ?done ?bound (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightColorIndex.time, LightMaskErase.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightColorIndex.time, LightMaskErase.time] <;> first | omega | (ring_nf; omega))))
  case start =>
    refine ⟨0,ν₀,?_,?_,pow₀,?_⟩
    · simp [update_frame_setLocal]
      exact (frame_append_zeros _ 1).symm
    · intro i hi
      omega
    · intro a ha
      exact keep₀ a (Or.inl ha.1)
  case round =>
    rintro j _ hj _ ⟨r,ν,rfl,written,pows,kept⟩
    have hc := LightColorIndex.meets (d := d+1) (m := j) (powers := work)
      hcolor herase ν p hw hspace hword pows (by omega) (by omega)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hc ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightColorIndex.time, LightMaskErase.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightColorIndex.time, LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightColorIndex.time, LightMaskErase.time] <;> omega)
      on_goal -1 => (rintro r' ν' ⟨hr,hmem⟩; try with_unfolding_none refine Ends.skip ?_))
    subst ν'
    have hcLt := LightColorIndex.color_lt p j
    have hcWord : (LightColorIndex.color p j : ℤ) ≤ lim.word := by omega
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (dst+j) (LightColorIndex.color p j : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hr, LightColorIndex.time, LightMaskErase.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hr, LightColorIndex.time, LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hr, LightColorIndex.time, LightMaskErase.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨by simp,r',Function.update ν (dst+j) (LightColorIndex.color p j : ℤ),
      by simp [update_frame_setLocal],?_,?_,?_⟩
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · rw [Function.update_of_ne (by omega)]
        exact written i hi
      · simp
    · intro i hi
      rw [Function.update_of_ne (by omega)]
      exact pows i hi
    · intro a ha
      rw [Function.update_of_ne (by omega)]
      exact kept a ha
  case done =>
    rintro _ _ ⟨r,ν,rfl,written,pows,kept⟩
    exact ⟨written,pows,kept⟩
  case bound =>
    rintro j _ hj _ ⟨r,ν,rfl,_,_,_⟩
    ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)

def program : Program :=
  [body 1 2,powTableBody,LightColorIndex.body 3,LightMaskErase.body 3]

theorem program_meets {W n dst work : ℕ} (μ : ℕ → ℤ) (p : Coloring.Parameter W)
    (hw : (lim.space : ℤ) ≤ lim.word) (hn : n ≤ 2^W)
    (hdst : dst+n ≤ work) (hspace : work+(W+1) ≤ lim.space)
    (hword : ((2^(W+1) : ℕ) : ℤ) ≤ lim.word) (hd : d+W+2 ≤ lim.depth) :
    Meets lim program 0 d [W,n,p.1.1.val,p.1.2.val,(p.2 (false,false)).val,
      (p.2 (false,true)).val,(p.2 (true,false)).val,(p.2 (true,true)).val,dst,work]
      μ (time W n) (fun _ ν =>
        (∀ i < n, ν (dst+i) = (LightColorIndex.color p i : ℤ)) ∧
        Powers ν work W ∧ KeptBut μ ν work dst n) :=
  meets rfl rfl rfl rfl μ p hw hn hdst hspace hword hd

theorem time_bound (W n : ℕ) : time W n ≤ 600*(W+1)*(n+1) := by
  unfold time powTableTime LightColorIndex.time LightMaskErase.time
  nlinarith

end ThreeSum.LightColorArray
end

section
/-! unit: Submission.ThreeSum.LightColorClasses (from Submission/Submission/ThreeSum/LightColorClasses.lean) -/

/-!
# Original-array construction of all three color classes

A fixed six-procedure program builds the color array and extracts three
disjoint output segments with length headers. The third class is negated.
Original values and their multiplicities are kept until class normalization.
-/

namespace ThreeSum.LightColorClasses

open Light ColorClassLists

set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

/-- Source, length, binary width, two coordinates, four map entries,
color-array output, three class headers, scratch. -/
def body (pColors pFilter : ℕ) : Stmt :=
  (Stmt.seq (
  .call pColors [v 2,v 1,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 13] 14 ) (Stmt.seq (
  .call pFilter [v 0,v 9,v 10,v 1,k 0,k 1] 14 ) (Stmt.seq (
  .call pFilter [v 0,v 9,v 11,v 1,k 1,k 1] 14 ) (
  .call pFilter [v 0,v 9,v 12,v 1,k 2,(Expr.op Op.sub (k 0 ) ( k 1))] 14
))))

def time (W n : ℕ) : ℕ := LightColorArray.time W n+3*LightClassFilter.time n+200

structure Output {n W : ℕ} (p : Coloring.Parameter W) (x : Fin n → ℤ)
    (μ ν : ℕ → ℤ) (colors dst0 dst1 dst2 : ℕ) : Prop where
  colorValues : ∀ i < n, ν (colors+i) = (LightColorIndex.color p i : ℤ)
  header0 : ν dst0 = ((classList p x 0 1).length : ℤ)
  values0 : Seg ν (dst0+1) (classList p x 0 1)
  header1 : ν dst1 = ((classList p x 1 1).length : ℤ)
  values1 : Seg ν (dst1+1) (classList p x 1 1)
  header2 : ν dst2 = ((classList p x 2 (-1)).length : ℤ)
  values2 : Seg ν (dst2+1) (classList p x 2 (-1))
  kept : Kept μ ν colors

structure Procs (P : Program) (pMain : ℕ) where
  pColors : ℕ
  pPowers : ℕ
  pColor : ℕ
  pErase : ℕ
  pFilter : ℕ
  colors : P[pColors]? = some (LightColorArray.body pPowers pColor)
  powers : P[pPowers]? = some powTableBody
  color : P[pColor]? = some (LightColorIndex.body pErase)
  erase : P[pErase]? = some (LightMaskErase.body pErase)
  filter : P[pFilter]? = some LightClassFilter.body
  main : P[pMain]? = some (body pColors pFilter)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem Procs.meets {pMain src n W colors dst0 dst1 dst2 work U : ℕ} {μ : ℕ → ℤ}
    (C : Procs P pMain) (p : Coloring.Parameter W) (x : Fin n → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hn : n ≤ 2^W)
    (hsrc : src+n ≤ colors) (hcolors : colors+n ≤ dst0)
    (h0 : dst0+(n+1) ≤ dst1) (h1 : dst1+(n+1) ≤ dst2) (h2 : dst2+(n+1) ≤ work)
    (hspace : work+(W+1) ≤ lim.space)
    (hword : ((2^(W+1) : ℕ) : ℤ) ≤ lim.word) (hU : (U : ℤ) ≤ lim.word)
    (hd : d+W+3 ≤ lim.depth) (hread : Seg μ src (List.ofFn x))
    (hbound : ∀ i, |x i| ≤ (U : ℤ)) :
    Meets lim P pMain d [src,n,W,p.1.1.val,p.1.2.val,(p.2 (false,false)).val,
      (p.2 (false,true)).val,(p.2 (true,false)).val,(p.2 (true,true)).val,
      colors,dst0,dst1,dst2,work] μ (time W n)
      (fun _ ν => Output p x μ ν colors dst0 dst1 dst2) := by
  have hW := p.1.1.isLt
  have h3 : (3 : ℤ) ≤ lim.word := by
    have hh : 2^2 ≤ 2^(W+1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hh' : (4 : ℤ) ≤ ((2^(W+1) : ℕ) : ℤ) := by exact_mod_cast hh
    omega
  have read : ∀ i < n, μ (src+i) = value x i := by
    intro i hi
    have hh := hread i (by simpa using hi)
    simpa only [List.getElem_ofFn,← value_fin x ⟨i,hi⟩] using hh
  have bound : ∀ i < n, |value x i| ≤ (U : ℤ) := by
    intro i hi
    simpa only [value,hi,dite_true] using hbound ⟨i,hi⟩
  have len0 := length_classList_le p x 0 1
  have len1 := length_classList_le p x 1 1
  apply Meets.of_body C.main
  unfold body time
  have hc := LightColorArray.meets (d := d+1) (n := n) (dst := colors) (work := work)
    C.colors C.powers C.color C.erase μ p hw hn (by omega) hspace hword (by omega)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hc ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightColorArray.time, LightColorIndex.time, LightMaskErase.time, LightClassFilter.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightColorArray.time, LightColorIndex.time, LightMaskErase.time, LightClassFilter.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightColorArray.time, LightColorIndex.time, LightMaskErase.time, LightClassFilter.time] <;> omega)
      on_goal -1 => (rintro r ν₁ ⟨color₁,_,keep₁⟩; try with_unfolding_none refine Ends.skip ?_))
  have read₁ : ∀ i < n, ν₁ (src+i) = value x i := by
    intro i hi
    exact (keep₁ _ ⟨by omega,Or.inl (by omega)⟩).trans (read i hi)
  have hf0 := LightClassFilter.meets (d := d+1) (μ := ν₁) (src := src) (colors := colors)
    (dst := dst0) (n := n) (want := 0) (scale := 1) (U := U) C.filter
    (value x) (LightColorIndex.color p) hw h3 (by omega) hcolors (by omega)
    (by decide) (by norm_num) hU read₁ color₁ (fun i _ => LightColorIndex.color_lt p i) bound
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hf0 _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hf0 ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightColorArray.time, LightColorIndex.time, LightMaskErase.time, LightClassFilter.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightColorArray.time, LightColorIndex.time, LightMaskErase.time, LightClassFilter.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightColorArray.time, LightColorIndex.time, LightMaskErase.time, LightClassFilter.time] <;> omega)
      on_goal -1 => (rintro r ν₂ ⟨_,header0,values0,keep₂⟩; try with_unfolding_none refine Ends.skip ?_))
  have read₂ : ∀ i < n, ν₂ (src+i) = value x i := by
    intro i hi
    exact (keep₂ _ (Or.inl (by omega))).trans (read₁ i hi)
  have color₂ : ∀ i < n, ν₂ (colors+i) = (LightColorIndex.color p i : ℤ) := by
    intro i hi
    exact (keep₂ _ (Or.inl (by omega))).trans (color₁ i hi)
  have hf1 := LightClassFilter.meets (d := d+1) (μ := ν₂) (src := src) (colors := colors)
    (dst := dst1) (n := n) (want := 1) (scale := 1) (U := U) C.filter
    (value x) (LightColorIndex.color p) hw h3 (by omega) (by omega) (by omega)
    (by decide) (by norm_num) hU read₂ color₂ (fun i _ => LightColorIndex.color_lt p i) bound
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hf1 _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hf1 ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightColorArray.time, LightColorIndex.time, LightMaskErase.time, LightClassFilter.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightColorArray.time, LightColorIndex.time, LightMaskErase.time, LightClassFilter.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightColorArray.time, LightColorIndex.time, LightMaskErase.time, LightClassFilter.time] <;> omega)
      on_goal -1 => (rintro r ν₃ ⟨_,header1,values1,keep₃⟩; try with_unfolding_none refine Ends.skip ?_))
  have read₃ : ∀ i < n, ν₃ (src+i) = value x i := by
    intro i hi
    exact (keep₃ _ (Or.inl (by omega))).trans (read₂ i hi)
  have color₃ : ∀ i < n, ν₃ (colors+i) = (LightColorIndex.color p i : ℤ) := by
    intro i hi
    exact (keep₃ _ (Or.inl (by omega))).trans (color₂ i hi)
  have hf2 := LightClassFilter.meets (d := d+1) (μ := ν₃) (src := src) (colors := colors)
    (dst := dst2) (n := n) (want := 2) (scale := -1) (U := U) C.filter
    (value x) (LightColorIndex.color p) hw h3 (by omega) (by omega) (by omega)
    (by decide) (by norm_num) hU read₃ color₃ (fun i _ => LightColorIndex.color_lt p i) bound
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hf2 _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hf2 ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightColorArray.time, LightColorIndex.time, LightMaskErase.time, LightClassFilter.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightColorArray.time, LightColorIndex.time, LightMaskErase.time, LightClassFilter.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightColorArray.time, LightColorIndex.time, LightMaskErase.time, LightClassFilter.time] <;> omega)
      on_goal -1 => (rintro r ν₄ ⟨_,header2,values2,keep₄⟩; try with_unfolding_none refine Ends.skip ?_))
  refine ⟨?_,?_,?_,?_,?_,header2,values2,?_⟩
  · intro i hi
    exact (keep₄ _ (Or.inl (by omega))).trans (color₃ i hi)
  · exact (keep₄ _ (Or.inl (by omega))).trans
      ((keep₃ _ (Or.inl (by omega))).trans header0)
  · exact (values0.of_sameOutside keep₃ (Or.inl (by change dst0+1+(classList p x 0 1).length ≤ dst1; omega))).of_sameOutside
      keep₄ (Or.inl (by change dst0+1+(classList p x 0 1).length ≤ dst2; omega))
  · exact (keep₄ _ (Or.inl (by omega))).trans header1
  · exact values1.of_sameOutside keep₄ (Or.inl (by change dst1+1+(classList p x 1 1).length ≤ dst2; omega))
  · intro a ha
    exact (keep₄ _ (Or.inl (by omega))).trans
      ((keep₃ _ (Or.inl (by omega))).trans
        ((keep₂ _ (Or.inl (by omega))).trans (keep₁ _ ⟨by omega,Or.inl ha⟩)))

def program : Program :=
  [body 1 5,LightColorArray.body 2 3,powTableBody,LightColorIndex.body 4,
    LightMaskErase.body 4,LightClassFilter.body]

def programProcs : Procs program 0 := ⟨1,2,3,4,5,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem program_meets {src n W colors dst0 dst1 dst2 work U : ℕ} {μ : ℕ → ℤ}
    (p : Coloring.Parameter W) (x : Fin n → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hn : n ≤ 2^W)
    (hsrc : src+n ≤ colors) (hcolors : colors+n ≤ dst0)
    (h0 : dst0+(n+1) ≤ dst1) (h1 : dst1+(n+1) ≤ dst2) (h2 : dst2+(n+1) ≤ work)
    (hspace : work+(W+1) ≤ lim.space)
    (hword : ((2^(W+1) : ℕ) : ℤ) ≤ lim.word) (hU : (U : ℤ) ≤ lim.word)
    (hd : d+W+3 ≤ lim.depth) (hread : Seg μ src (List.ofFn x))
    (hbound : ∀ i, |x i| ≤ (U : ℤ)) :
    Meets lim program 0 d [src,n,W,p.1.1.val,p.1.2.val,(p.2 (false,false)).val,
      (p.2 (false,true)).val,(p.2 (true,false)).val,(p.2 (true,true)).val,
      colors,dst0,dst1,dst2,work] μ (time W n)
      (fun _ ν => Output p x μ ν colors dst0 dst1 dst2) :=
  programProcs.meets p x hw hn hsrc hcolors h0 h1 h2 hspace hword hU hd hread hbound

theorem time_bound (W n : ℕ) : time W n ≤ 1200*(W+1)*(n+1) := by
  have h := LightColorArray.time_bound W n
  unfold time LightClassFilter.time
  nlinarith

end ThreeSum.LightColorClasses
end

section
/-! unit: Submission.ThreeSum.LightColorBands (from Submission/Submission/ThreeSum/LightColorBands.lean) -/

/-!
# Original input to normalized color bands

This fixed program computes index colors, writes the three class arrays and
their headers, then reads those headers into the existing normalization and
owner-table program. All buffers and resource bounds depend on the original
input length, rather than on externally supplied color-class lengths.
-/

namespace ThreeSum.LightColorBands

open Light ColorClassLists

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-- Original array/length/width, six coloring parameters, color and class
buffers, band size, three value/endpoint pairs, and scratch. -/
def body (pClasses pBands : ℕ) : Stmt :=
  (Stmt.seq (
  .call pClasses [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 20] 21 ) (
  .call pBands [(Expr.op Op.add (v 10 ) ( k 1)),M (v 10),(Expr.op Op.add (v 11 ) ( k 1)),M (v 11),
    (Expr.op Op.add (
    v 12 ) ( k 1)),M (v 12),v 13,v 14,v 15,v 16,v 17,v 18,v 19,v 20] 0
))

def time (W n g : ℕ) : ℕ := LightColorClasses.time W n+ColorBandBounds.time n g+300
def space (work W n g : ℕ) : ℕ := ColorBandBounds.space work n g+W+1
def word (W n g U : ℕ) : ℕ := 2^(W+1)+ColorBandBounds.word n g U+U
def depth (W n g : ℕ) : ℕ := W+ColorBandBounds.depth n g+5

theorem class_bounded {n W U : ℕ} (p : Coloring.Parameter W) (x : Fin n → ℤ)
    (c : ℕ) (scale : ℤ) (hs : |scale| ≤ 1) (hx : ∀ i, |x i| ≤ (U : ℤ)) :
    ∀ z ∈ classList p x c scale, |z| ≤ (U : ℤ) := by
  intro z hz
  obtain ⟨i,hi,_,rfl⟩ :=
    (LightClassFilter.mem_items (value x) (LightColorIndex.color p) c scale n z).mp hz
  have hv : |value x i| ≤ (U : ℤ) := by
    simpa only [value,hi,dite_true] using hx ⟨i,hi⟩
  rw [abs_mul]
  calc
    |scale| * |value x i| ≤ 1 * (U : ℤ) :=
      mul_le_mul hs hv (abs_nonneg _) (by norm_num)
    _ = (U : ℤ) := one_mul _

structure Procs (P : Program) (pMain : ℕ) where
  pClasses : ℕ
  pBands : ℕ
  classes : LightColorClasses.Procs P pClasses
  bands : LightBandPreprocessing.Procs P pBands
  main : P[pMain]? = some (body pClasses pBands)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem Procs.meets {pMain src n W colors dst0 dst1 dst2 g av ae bv be cv ce work U : ℕ}
    {μ : ℕ → ℤ} (R : Procs P pMain) (p : Coloring.Parameter W) (x : Fin n → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hn : n ≤ 2^W) (hg : 0 < g)
    (hsrc : src+n ≤ colors) (hcolors : colors+n ≤ dst0)
    (h0 : dst0+n+1 ≤ dst1) (h1 : dst1+n+1 ≤ dst2) (h2 : dst2+n+1 ≤ av)
    (hav : av+n ≤ ae) (hae : ae+2+2*n ≤ bv)
    (hbv : bv+n ≤ be) (hbe : be+2+2*n ≤ cv)
    (hcv : cv+n ≤ ce) (hce : ce+2+2*n ≤ work)
    (hspace : space work W n g ≤ lim.space)
    (hword : (word W n g U : ℤ) ≤ lim.word) (hd : d+depth W n g ≤ lim.depth)
    (hread : Seg μ src (List.ofFn x)) (hbound : ∀ i, |x i| ≤ (U : ℤ)) :
    Meets lim P pMain d [src,n,W,p.1.1.val,p.1.2.val,(p.2 (false,false)).val,
      (p.2 (false,true)).val,(p.2 (true,false)).val,(p.2 (true,true)).val,
      colors,dst0,dst1,dst2,g,av,ae,bv,be,cv,ce,work] μ (time W n g)
      (fun r ν => LightBandPreprocessing.Output ν av ae bv be cv ce work g hg
        (classList p x 0 1) (classList p x 1 1) (classList p x 2 (-1)) r ∧
          Kept μ ν colors) := by
  have len0 := length_classList_le p x 0 1
  have len1 := length_classList_le p x 1 1
  have len2 := length_classList_le p x 2 (-1)
  have lens := class_lengths_sum p x
  have hs : work+(W+1) ≤ lim.space := by
    unfold space ColorBandBounds.space at hspace
    omega
  have hp : ((2^(W+1) : ℕ) : ℤ) ≤ lim.word := by
    exact (Int.ofNat_le.mpr (show 2^(W+1) ≤ word W n g U by
      unfold word; omega)).trans hword
  have hU : (U : ℤ) ≤ lim.word := by
    exact (Int.ofNat_le.mpr (show U ≤ word W n g U by
      unfold word; omega)).trans hword
  have hcDepth : d+1+W+3 ≤ lim.depth := by unfold depth at hd; omega
  have hsBand : LightBandPreprocessing.space work
      (classList p x 0 1).length (classList p x 1 1).length
      (classList p x 2 (-1)).length g ≤ lim.space := by
    have hh := ColorBandBounds.space_le (work := work) (g := g) lens
    unfold space at hspace
    omega
  have hwBand : (LightBandPreprocessing.word
      (classList p x 0 1).length (classList p x 1 1).length
      (classList p x 2 (-1)).length g U : ℤ) ≤ lim.word := by
    exact (Int.ofNat_le.mpr ((ColorBandBounds.word_le (g := g) (U := U) lens).trans
      (show ColorBandBounds.word n g U ≤ word W n g U by unfold word; omega))).trans hword
  have hdBand : d+1+LightBandPreprocessing.depth
      (classList p x 0 1).length (classList p x 1 1).length
      (classList p x 2 (-1)).length g ≤ lim.depth := by
    have hh := ColorBandBounds.depth_le (g := g) lens
    unfold depth at hd
    omega
  apply Meets.of_body R.main
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((R.classes.meets (d := d+1) p x hw hn hsrc hcolors (by omega) (by omega) (by omega) hs hp hU hcDepth hread hbound) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (R.classes.meets (d := d+1) p x hw hn hsrc hcolors (by omega) (by omega) (by omega) hs hp hU hcDepth hread hbound) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightColorClasses.time, LightColorArray.time, LightColorIndex.time, LightMaskErase.time, LightClassFilter.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightColorClasses.time, LightColorArray.time, LightColorIndex.time, LightMaskErase.time, LightClassFilter.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightColorClasses.time, LightColorArray.time, LightColorIndex.time, LightMaskErase.time, LightClassFilter.time] <;> omega)
      on_goal -1 => (rintro r ν₁ hclasses; try with_unfolding_none refine Ends.skip ?_))
  have h0Read := hclasses.header0
  have h1Read := hclasses.header1
  have h2Read := hclasses.header2
  have hb := R.bands.meets (d := d+1) (srcA := dst0+1) (srcB := dst1+1) (srcC := dst2+1)
    (av := av) (ae := ae) (bv := bv) (be := be) (cv := cv) (ce := ce) (work := work)
    hw hg (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) hsBand hwBand hdBand
    hclasses.values0 hclasses.values1 hclasses.values2
    (class_bounded p x 0 1 (by norm_num) hbound)
    (class_bounded p x 1 1 (by norm_num) hbound)
    (class_bounded p x 2 (-1) (by norm_num) hbound)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((hb.mono_time (ColorBandBounds.time_le (g := g) lens)) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (hb.mono_time (ColorBandBounds.time_le (g := g) lens)) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h0Read, h1Read, h2Read, LightColorClasses.time, LightColorArray.time, LightColorIndex.time, LightMaskErase.time, LightClassFilter.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [h0Read, h1Read, h2Read, LightColorClasses.time, LightColorArray.time, LightColorIndex.time, LightMaskErase.time, LightClassFilter.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, h0Read, h1Read, h2Read, LightColorClasses.time, LightColorArray.time, LightColorIndex.time, LightMaskErase.time, LightClassFilter.time] <;> omega)
      on_goal -1 => (rintro result ν₂ ⟨hout,hkeep⟩; try with_unfolding_none refine Ends.skip ?_))
  refine ⟨hout,?_⟩
  intro a ha
  exact (hkeep a (by omega)).trans (hclasses.kept a ha)

/-- Keep the already checked twenty-procedure band implementation at its
original indices; append the original-array constructor and its callees. -/
def program : Program := LightBandPreprocessing.program ++
  [body 21 0,LightColorClasses.body 22 26,LightColorArray.body 23 24,powTableBody,
    LightColorIndex.body 25,LightMaskErase.body 25,LightClassFilter.body]

def programProcs : Procs program 20 where
  pClasses := 21
  pBands := 0
  classes := ⟨22,23,24,25,26,rfl,rfl,rfl,rfl,rfl,rfl⟩
  bands := {
    pPrepare := 1
    pEnumerate := 12
    prepare := ⟨2,8,9,10,11,⟨3,4,5,6,7,⟨rfl,rfl,rfl,rfl⟩,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩
    enumerate := ⟨13,⟨14,15,16,17,18,19,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
    main := rfl }
  main := rfl

theorem program_length : program.length = 27 := rfl

theorem program_meets {src n W colors dst0 dst1 dst2 g av ae bv be cv ce work U : ℕ}
    {μ : ℕ → ℤ} (p : Coloring.Parameter W) (x : Fin n → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hn : n ≤ 2^W) (hg : 0 < g)
    (hsrc : src+n ≤ colors) (hcolors : colors+n ≤ dst0)
    (h0 : dst0+n+1 ≤ dst1) (h1 : dst1+n+1 ≤ dst2) (h2 : dst2+n+1 ≤ av)
    (hav : av+n ≤ ae) (hae : ae+2+2*n ≤ bv)
    (hbv : bv+n ≤ be) (hbe : be+2+2*n ≤ cv)
    (hcv : cv+n ≤ ce) (hce : ce+2+2*n ≤ work)
    (hspace : space work W n g ≤ lim.space)
    (hword : (word W n g U : ℤ) ≤ lim.word) (hd : d+depth W n g ≤ lim.depth)
    (hread : Seg μ src (List.ofFn x)) (hbound : ∀ i, |x i| ≤ (U : ℤ)) :
    Meets lim program 20 d [src,n,W,p.1.1.val,p.1.2.val,(p.2 (false,false)).val,
      (p.2 (false,true)).val,(p.2 (true,false)).val,(p.2 (true,true)).val,
      colors,dst0,dst1,dst2,g,av,ae,bv,be,cv,ce,work] μ (time W n g)
      (fun r ν => LightBandPreprocessing.Output ν av ae bv be cv ce work g hg
        (classList p x 0 1) (classList p x 1 1) (classList p x 2 (-1)) r ∧
          Kept μ ν colors) :=
  programProcs.meets p x hw hn hg hsrc hcolors h0 h1 h2 hav hae hbv hbe hcv hce
    hspace hword hd hread hbound

theorem time_bound (W n g : ℕ) :
    time W n g ≤ 1200*(W+1)*(n+1)+ColorBandBounds.time n g+300 := by
  have h := LightColorClasses.time_bound W n
  unfold time
  omega

end ThreeSum.LightColorBands
end


