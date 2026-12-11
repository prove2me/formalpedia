-- Prove2me | Definitions.hex_8e.hex_5c.Def_ThreeSumFull10fix2
-- name    : ThreeSumFull10fix2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T01:23:04.510149+00:00
-- url     : https://prove2.me/theorems/8e5c5524-f828-5f18-8aee-1d21fb3a5c52
-- title:
--   ThreeSumFull10fix2
-- statement:
--   ThreeSumFull10fix2 following canonical handoff handoffs/threesum/10fix2/chunk_10fix2.lean. Three-sum full-closure chunk 10fix2 continuing the ThreeSumFull sequence; predecessor ThreeSumFull09fix2 is now published (job 783a5bf5 PUBLISHED tid 18d2b186-6289-59a2-b98b-39b535a75d7a, run161 GET-once). Prelude-free (count 0 recomputed run161); imports Def_ThreeSumFull09fix2. Sandbox-validated under Lean v4.33.1 (cont-7 build EXIT0 + gate161 own rebuild EXIT0).
-- source:
--   Local v4.33.1 port; see handoffs/threesum/10fix2/chunk_10fix2.lean (gate run161).

import Definitions.hex_18.hex_d2.Def_ThreeSumFull09fix2
import Mathlib
import Mathlib.Data.List.Sublists
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

section
/-! unit: Submission.ThreeSum.LightLocalCoverTables (from Submission/Submission/ThreeSum/LightLocalCoverTables.lean) -/

/-!
# Exact semantic interfaces for constructed local-cover tables

The concrete matrix constructor uses the unchanged radix enumeration of
the original local maps. Its retained histograms and gathered coefficient
rows are identified with the original occurrence-indexed encoding.
-/

namespace ThreeSum.LightLocalCoverTables

open Light LocalHashMoments LocalCoverBounds GlobalEncoding LightLocalCoverSchedule

def Data (μ : ℕ → ℤ) (h maps hist0 hist1 matrixPtr : ℕ) : Prop :=
  LightLocalCoverMatrix.Tables μ (512*h) (LocalMaskGraph.vertexCount (512*h) h)
    (localPrime h) (localBucketCap h) maps hist0 hist1 matrixPtr
    (LocalMaskGraph.maskAt (512*h) h) (LocalCoverMatrix.bits (512*h) h)
    (fun j => LocalMaskHashes.coeff false (candidate h j))
    (fun j => LocalMaskHashes.coeff true (candidate h j)) (rows h)

def ScheduleRows (μ : ℕ → ℤ) (h dst : ℕ) : Prop :=
  ∀ s < scheduleSize h, ∀ i < 512*h,
    μ (dst+s*(2*(512*h))+i) = (BlockCoefficientRows.mapRow h false s i : ℤ) ∧
    μ (dst+s*(2*(512*h))+512*h+i) = (BlockCoefficientRows.mapRow h true s i : ℤ)

theorem coeff_digit (h j : ℕ) (b : Bool) (i : Fin (512*h)) :
    LocalMaskHashes.coeff b (candidate h j) i.val =
      WeightEnumeration.digit (localPrime h) (2*(512*h)) j (2*i.val+(if b then 1 else 0)) := by
  simp only [LocalMaskHashes.coeff,OneHotMask.extend_fin,candidate,
    WeightEnumeration.decodedWeight_val,WeightEnumeration.coordinateIndex]

theorem entry_eq (h j r : ℕ) :
    LightLocalCoverCandidate.entry (512*h) (LocalMaskGraph.vertexCount (512*h) h)
      (localPrime h) (localBucketCap h) (LocalMaskGraph.maskAt (512*h) h)
      (LocalCoverMatrix.bits (512*h) h)
      (LocalMaskHashes.coeff false (candidate h j))
      (LocalMaskHashes.coeff true (candidate h j)) r = matrix h j r := rfl

theorem Data.matrix_read {μ : ℕ → ℤ} {h maps hist0 hist1 matrixPtr : ℕ}
    (H : Data μ h maps hist0 hist1 matrixPtr) {j r : ℕ} (hj : j < rows h) (hr : r < cols h) :
    μ (matrixPtr+j*cols h+r) = (matrix h j r : ℤ) := (H j hj).2.2 r hr

theorem Data.counts_read {μ : ℕ → ℤ} {h maps hist0 hist1 matrixPtr : ℕ}
    (H : Data μ h maps hist0 hist1 matrixPtr) {j r : ℕ} (hj : j < rows h) (hr : r < localPrime h) :
    μ (hist0+j*localPrime h+r) = (LocalCoverMatrix.leftCount (candidate h j) h r : ℤ) ∧
    μ (hist1+j*localPrime h+r) = (LocalCoverMatrix.rightCount (candidate h j) h r : ℤ) :=
  (H j hj).2.1 r hr

theorem Data.selected_counts {μ : ℕ → ℤ} {h maps hist0 hist1 matrixPtr : ℕ}
    (H : Data μ h maps hist0 hist1 matrixPtr) (s : Occurrence h) {r : ℕ} (hr : r < localPrime h) :
    μ (hist0+candidateAt h s*localPrime h+r) =
      (HashFamily.bucketSize (LocalGraph.leftVertices (512*h) h) (mapAt h s) (r : LocalField h) : ℤ) ∧
    μ (hist1+candidateAt h s*localPrime h+r) =
      (HashFamily.bucketSize (LocalGraph.rightVertices (512*h) h) (mapAt h s) (r : LocalField h) : ℤ) := by
  have hc := H.counts_read (candidateAt_lt h s) hr
  rw [leftCount_candidateAt h s hr,rightCount_candidateAt h s hr] at hc
  exact hc

theorem Data.of_kept {μ ν : ℕ → ℤ} {h maps hist0 hist1 matrixPtr cut : ℕ}
    (H : Data μ h maps hist0 hist1 matrixPtr) (K : Kept μ ν cut)
    (hmaps : maps+rows h*(2*(512*h)) ≤ cut)
    (hhist0 : hist0+rows h*localPrime h ≤ cut)
    (hhist1 : hist1+rows h*localPrime h ≤ cut)
    (hmatrix : matrixPtr+rows h*cols h ≤ cut) : Data ν h maps hist0 hist1 matrixPtr := by
  intro j hj
  obtain ⟨hc,hh,he⟩ := H j hj
  have hm := Nat.mul_le_mul_right (2*(512*h)) (show j+1 ≤ rows h by omega)
  have hp := Nat.mul_le_mul_right (localPrime h) (show j+1 ≤ rows h by omega)
  have hx := Nat.mul_le_mul_right (cols h) (show j+1 ≤ rows h by omega)
  simp only [Nat.add_mul,one_mul] at hm hp hx
  refine ⟨?_,?_,?_⟩
  · intro i hi
    rw [K _ (by omega),K _ (by omega)]
    exact hc i hi
  · intro r hr
    rw [K _ (by omega),K _ (by omega)]
    exact hh r hr
  · intro r hr
    change ν (matrixPtr+j*cols h+r) = _
    rw [K _ (by change r < cols h at hr; omega)]
    exact he r hr

theorem Data.gathered_schedule {μ ν : ℕ → ℤ} {h maps hist0 hist1 matrixPtr dst : ℕ}
    (H : Data μ h maps hist0 hist1 matrixPtr)
    (hcopy : ∀ s < scheduleSize h, ∀ a < 2*(512*h),
      ν (dst+s*(2*(512*h))+a) = μ (maps+(indices h).getD s 0*(2*(512*h))+a)) :
    ScheduleRows ν h dst := by
  intro s hs i hi
  let o : Occurrence h := ⟨s,hs⟩
  have hc := ((H (candidateAt h o) (candidateAt_lt h o)).1).decodedWeight ⟨i,hi⟩
  change
    μ (maps+candidateAt h o*(2*(512*h))+i) = ((candidate h (candidateAt h o) (⟨i,hi⟩,false)).val : ℤ) ∧
    μ (maps+candidateAt h o*(2*(512*h))+512*h+i) = ((candidate h (candidateAt h o) (⟨i,hi⟩,true)).val : ℤ) at hc
  rw [candidateAt_mapAt h o] at hc
  rw [BlockCoefficientRows.mapRow_fin false o ⟨i,hi⟩,
    BlockCoefficientRows.mapRow_fin true o ⟨i,hi⟩]
  constructor
  · rw [hcopy s hs i (by omega)]
    exact hc.1
  · have he := hcopy s hs (512*h+i) (by omega)
    rw [← Nat.add_assoc,← Nat.add_assoc] at he
    rw [he]
    exact hc.2

end ThreeSum.LightLocalCoverTables
end

section
/-! unit: Submission.ThreeSum.BlockSourceCoverInput (from Submission/Submission/ThreeSum/BlockSourceCoverInput.lean) -/

/-!
# Constructed local-cover output as source-encoding input

This adapter connects the actual cover builder's retained candidate tables
and gathered occurrence rows to the exact reads used by source preparation.
Occurrence order, repeated candidates, and both independent bucket tables
are preserved without further searching or histogram construction.
-/

namespace ThreeSum.BlockSourceCoverInput

open Light GlobalEncoding LocalCoverBounds BlockCoefficientRows BlockSourceFlags

structure Input (μ : ℕ → ℤ) (h maps candidates histL histR : ℕ) : Prop where
  candidates : ∀ s : Occurrence h,
    μ (candidates+s.val) = (LightLocalCoverSchedule.candidateAt h s : ℤ)
  leftRows : ∀ s < scheduleSize h, ∀ t < 512*h,
    μ (maps+2*(512*h)*s+t) = (mapRow h false s t : ℤ)
  rightRows : ∀ s < scheduleSize h, ∀ t < 512*h,
    μ (maps+2*(512*h)*s+512*h+t) = (mapRow h true s t : ℤ)
  leftCounts : ∀ k < LightLocalCoverSchedule.rows h, ∀ r < localPrime h,
    μ (histL+k*localPrime h+r) = (leftCount h k r : ℤ)
  rightCounts : ∀ k < LightLocalCoverSchedule.rows h, ∀ r < localPrime h,
    μ (histR+k*localPrime h+r) = (rightCount h k r : ℤ)

theorem of_cover {μ : ℕ → ℤ} {h allMaps matrix maps candidates histL histR : ℕ}
    (H : LightLocalCoverTables.Data μ h allMaps histL histR matrix)
    (R : LightLocalCoverTables.ScheduleRows μ h maps)
    (I : ∀ s : Occurrence h,
      μ (candidates+s.val) = (LightLocalCoverSchedule.candidateAt h s : ℤ)) :
    Input μ h maps candidates histL histR := by
  refine ⟨I,?_,?_,?_,?_⟩
  · intro s hs t ht
    simpa only [Nat.mul_comm s (2*(512*h))] using (R s hs t ht).1
  · intro s hs t ht
    simpa only [Nat.mul_comm s (2*(512*h))] using (R s hs t ht).2
  · intro k hk r hr
    exact (H.counts_read hk hr).1
  · intro k hk r hr
    exact (H.counts_read hk hr).2

theorem Input.of_kept {μ ν : ℕ → ℤ} {h maps candidates histL histR bound : ℕ}
    (H : Input μ h maps candidates histL histR) (K : Kept μ ν bound)
    (hmaps : maps+2*(512*h)*scheduleSize h ≤ bound)
    (hcandidates : candidates+scheduleSize h ≤ bound)
    (hleft : histL+LightLocalCoverSchedule.rows h*localPrime h ≤ bound)
    (hright : histR+LightLocalCoverSchedule.rows h*localPrime h ≤ bound) :
    Input ν h maps candidates histL histR := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro s
    rw [K _ (by have hs := s.isLt; omega)]
    exact H.candidates s
  · intro s hs t ht
    have he := Nat.mul_le_mul_left (2*(512*h)) (show s+1 ≤ scheduleSize h by omega)
    simp only [Nat.mul_add,Nat.mul_one] at he
    rw [K _ (by omega)]
    exact H.leftRows s hs t ht
  · intro s hs t ht
    have he := Nat.mul_le_mul_left (2*(512*h)) (show s+1 ≤ scheduleSize h by omega)
    simp only [Nat.mul_add,Nat.mul_one] at he
    rw [K _ (by omega)]
    exact H.rightRows s hs t ht
  · intro k hk r hr
    have he := Nat.mul_le_mul_right (localPrime h) (show k+1 ≤ LightLocalCoverSchedule.rows h by omega)
    simp only [Nat.add_mul,Nat.one_mul] at he
    rw [K _ (by omega)]
    exact H.leftCounts k hk r hr
  · intro k hk r hr
    have he := Nat.mul_le_mul_right (localPrime h) (show k+1 ≤ LightLocalCoverSchedule.rows h by omega)
    simp only [Nat.add_mul,Nat.one_mul] at he
    rw [K _ (by omega)]
    exact H.rightCounts k hk r hr

end ThreeSum.BlockSourceCoverInput
end

section
/-! unit: Submission.ThreeSum.LightBlockSourceRetainedHost (from Submission/Submission/ThreeSum/LightBlockSourceRetainedHost.lean) -/

/-!
# Per-occurrence source construction with shared band histograms

For a fixed band pair, modulus, and common offset, this host constructs its
own compact masks, coefficient rows, endpoint arrays, and independent flags.
It then gathers from the retained band histograms and constructs both exact
original suffix-stage families. Histogram scans belong outside this loop.
-/

namespace ThreeSum.LightBlockSourceRetainedHost

open Light BlockEncoding GlobalEncoding BlockIndex BlockCoefficientRows
open SubsetAddress LightSubsetAddress LightPascal LocalCoverBounds BlockSourceFlags
open BlockSourceEncoding LightBlockSourceBuild

set_option maxHeartbeats 4000000
set_option maxRecDepth 14000

def body (pEnum pPrepare pStages : ℕ) : Stmt :=
  (Stmt.seq (
  .call pEnum [(Expr.op Op.mul (v 0 ) ( v 1)),v 5,v 14,v 25] 26 ) (Stmt.seq (
  .call pPrepare [v 0,v 1,v 2,v 3,v 4,v 7,v 8,v 9,v 10,v 11,v 14,v 26,
    v 15,v 16,v 17,v 18,v 19,v 23,v 24,v 25] 27 ) (Stmt.seq (
  .call pStages [v 17,v 19,v 12,v 20,v 6,v 25,(Expr.op Op.mul (v 0 ) ( v 1)),v 5,v 22,v 26] 27 ) (
  .call pStages [v 18,(Expr.op Op.add (v 19 ) ( v 26)),v 13,v 21,v 6,v 25,(Expr.op Op.mul (v 0 ) ( v 1)),v 5,v 22,v 26] 27
))))

def time (h J cut : ℕ) : ℕ :=
  LightDownsetEnumerationSetup.time (J*(512*h)) cut+
  LightSourcePreparation.time (downsetCap (J*(512*h)) cut) J (512*h) (localPrime h)+
  LightSourceRetainedStages.time (J*(512*h)) cut (endpointBound h J)+
  LightSourceRetainedStages.time (J*(512*h)) cut (endpointBound h J)+500

def space (work h J : ℕ) : ℕ :=
  max (work+(J*(512*h)+1))
    (max (LightSourcePreparation.space work J (512*h) (localPrime h))
      (LightSourceRetainedStages.space work (J*(512*h)) (endpointBound h J)))

def word (NL NR h J : ℕ) : ℕ :=
  2^(J*(512*h)+1)+
  LightSourcePreparation.word J (512*h) (localPrime h) (localPrime h)
    ((512*h).choose h) (localBucketCap h)+
  LightSourceRetainedStages.word (J*(512*h)) (modulus h J) (endpointBound h J) NL+
  LightSourceRetainedStages.word (J*(512*h)) (modulus h J) (endpointBound h J) NR

structure Procs (P : Program) (pMain : ℕ) where
  pEnum : ℕ
  pPowers : ℕ
  pDownset : ℕ
  pLayer : ℕ
  pPrepare : ℕ
  pStages : ℕ
  enumMain : P[pEnum]? = some (LightDownsetEnumerationSetup.body pPowers pDownset)
  powers : P[pPowers]? = some powTableBody
  downset : P[pDownset]? = some (LightDownsetEnumeration.body pLayer)
  layer : P[pLayer]? = some (LightSubsetEnumeration.body pLayer)
  prepare : LightSourcePreparation.Procs P pPrepare
  stages : LightSourceRetainedStages.Procs P pStages
  main : P[pMain]? = some (body pEnum pPrepare pStages)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem Procs.meets {β γ : Type*} [Fintype β] [Fintype γ] [DecidableEq β] [DecidableEq γ]
    {pMain : ℕ} (C : Procs P pMain)
    {μ : ℕ → ℤ} {h J cut p NL NR occ maps candidates histL histR sourceHistL sourceHistR
      masks coeff0 coeff1 rawLeft rawRight flags baseL baseR maskBase bitBase rowOut work : ℕ}
    {shift : ℤ} (B : Finset β) (b : β → ℤ) (A : Finset γ) (a : γ → ℤ)
    (q : GlobalOutput h J) (vL vR : ℕ → ℤ) (eL : Fin NL ≃ B) (eR : Fin NR ≃ A)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+J*(512*h)+9 ≤ lim.depth)
    (hcut : cut ≤ J*(512*h))
    (hocc : occ+J ≤ masks) (hmaps : maps+2*(512*h)*scheduleSize h ≤ masks)
    (hcandidates : candidates+scheduleSize h ≤ masks)
    (hleft : histL+LightLocalCoverSchedule.rows h*localPrime h ≤ masks)
    (hright : histR+LightLocalCoverSchedule.rows h*localPrime h ≤ masks)
    (hsourceHistL : sourceHistL+modulus h J ≤ masks)
    (hsourceHistR : sourceHistR+modulus h J ≤ masks)
    (hmasks : masks+downsetCap (J*(512*h)) cut ≤ coeff0)
    (hc0 : coeff0+J*(512*h) ≤ coeff1) (hc1 : coeff1+J*(512*h) ≤ rawLeft)
    (hrawLeft : rawLeft+downsetCap (J*(512*h)) cut ≤ rawRight)
    (hrawRight : rawRight+downsetCap (J*(512*h)) cut ≤ flags)
    (hflags : flags+2*downsetCap (J*(512*h)) cut+2 ≤ baseL)
    (hbaseL : baseL+(J*(512*h)+1)*downsetCap (J*(512*h)) cut ≤ baseR)
    (hbaseR : baseR+(J*(512*h)+1)*downsetCap (J*(512*h)) cut ≤ maskBase)
    (hmaskBase : maskBase+downsetCap (J*(512*h)) cut ≤ bitBase)
    (hbits : bitBase+J*(512*h) ≤ rowOut) (hrowOut : rowOut+2 ≤ work)
    (hspace : space work h J ≤ lim.space)
    (hword : (word NL NR h J : ℤ) ≤ lim.word)
    (hinputL : ∀ i : Fin NL, vL i.val = b (eL i))
    (hinputR : ∀ i : Fin NR, vR i.val = a (eR i))
    (hhistReadL : ∀ r < modulus h J,
      μ (sourceHistL+r) = (LightBlockSourceRetainedStages.histogram p (modulus h J) 0 vL NL r : ℤ))
    (hhistReadR : ∀ r < modulus h J,
      μ (sourceHistR+r) = (LightBlockSourceRetainedStages.histogram p (modulus h J) shift vR NR r : ℤ))
    (hoccRead : ∀ j < J, μ (occ+j) = (occurrenceIndices (outputOccurrences q) j : ℤ))
    (hcover : BlockSourceCoverInput.Input μ h maps candidates histL histR) :
    Meets lim P pMain d
      [J,512*h,h,localPrime h,localBucketCap h,cut,modulus h J,occ,maps,candidates,
        histL,histR,sourceHistL,sourceHistR,masks,coeff0,coeff1,rawLeft,rawRight,flags,
        baseL,baseR,maskBase,bitBase,rowOut,work]
      μ (time h J cut) (fun _ ν =>
        LightZetaStages.StoredThrough ν baseL cut (BlockIndexedQuery.leftSource (p : ℤ) B b q) (J*(512*h)) ∧
        LightZetaStages.StoredThrough ν baseR cut (BlockIndexedQuery.rightSource (p : ℤ) shift A a q) (J*(512*h)) ∧
        Kept μ ν masks) := by
  have hsEnum : work+(J*(512*h)+1) ≤ lim.space := (le_max_left _ _).trans hspace
  have hsRest := (le_max_right _ _).trans hspace
  have hsPrep : LightSourcePreparation.space work J (512*h) (localPrime h) ≤ lim.space :=
    (le_max_left _ _).trans hsRest
  have hsStages : LightSourceRetainedStages.space work (J*(512*h)) (endpointBound h J) ≤ lim.space :=
    (le_max_right _ _).trans hsRest
  have hwEnum : ((2^(J*(512*h)+1) : ℕ) : ℤ) ≤ lim.word := by
    have hh : 2^(J*(512*h)+1) ≤ word NL NR h J :=
      (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    exact (Int.ofNat_le.mpr hh).trans hword
  have hwPrep : (LightSourcePreparation.word J (512*h) (localPrime h) (localPrime h)
      ((512*h).choose h) (localBucketCap h) : ℤ) ≤ lim.word := by
    have hh : LightSourcePreparation.word J (512*h) (localPrime h) (localPrime h)
        ((512*h).choose h) (localBucketCap h) ≤ word NL NR h J :=
      (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    exact (Int.ofNat_le.mpr hh).trans hword
  have hwLeft : (LightSourceRetainedStages.word (J*(512*h)) (modulus h J) (endpointBound h J) NL : ℤ) ≤ lim.word := by
    have hh : LightSourceRetainedStages.word (J*(512*h)) (modulus h J) (endpointBound h J) NL ≤
        word NL NR h J := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
    exact (Int.ofNat_le.mpr hh).trans hword
  have hwRight : (LightSourceRetainedStages.word (J*(512*h)) (modulus h J) (endpointBound h J) NR : ℤ) ≤ lim.word := by
    have hh : LightSourceRetainedStages.word (J*(512*h)) (modulus h J) (endpointBound h J) NR ≤
        word NL NR h J := Nat.le_add_left _ _
    exact (Int.ofNat_le.mpr hh).trans hword
  have hwidth : (J : ℤ)*(512*(h : ℤ)) ≤ lim.word := by
    exact (by exact_mod_cast (show J*(512*h) ≤ lim.space by omega) :
      (J : ℤ)*(512*(h : ℤ)) ≤ lim.space).trans hw
  have hwidthNonneg : (0 : ℤ) ≤ (J : ℤ)*(512*(h : ℤ)) := by positivity
  apply Meets.of_body C.main
  unfold body time
  have he := LightDownsetEnumerationSetup.meets (d := d+1) (μ := μ) (L := J*(512*h))
    (cut := cut) (dst := masks) (work := work) C.enumMain C.powers C.downset C.layer
    hw hsEnum hwEnum hcut (by omega) (by omega)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (he _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen he ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightDownsetEnumerationSetup.time, LightDownsetEnumeration.time, LightSourcePreparation.time, LightSourceRetainedStages.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightDownsetEnumerationSetup.time, LightDownsetEnumeration.time, LightSourcePreparation.time, LightSourceRetainedStages.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightDownsetEnumerationSetup.time, LightDownsetEnumeration.time, LightSourcePreparation.time, LightSourceRetainedStages.time] <;> omega)
      on_goal -1 => (rintro count ν₁ ⟨hcount,hseg,_,kept₁⟩; try with_unfolding_none refine Ends.skip ?_))
  subst count
  have keptEnum : Kept μ ν₁ masks := by
    intro x hx
    exact kept₁ x ⟨by omega,Or.inl hx⟩
  have hcover' := hcover.of_kept keptEnum hmaps hcandidates hleft hright
  have hocc' : ∀ j < J, ν₁ (occ+j) = (occurrenceIndices (outputOccurrences q) j : ℤ) := by
    intro j hj
    exact (keptEnum _ (by omega)).trans (hoccRead j hj)
  have hmaskRead : ∀ i < downsetCap (J*(512*h)) cut,
      ν₁ (masks+i) = (subsetMask (indexSet (BlockSourceTableLayout.sets h J cut i)) : ℤ) := by
    intro i hi
    rw [BlockSourceTableLayout.mask_sets hi,SourceTableLayout.maskAt,
      List.getD_eq_getElem _ _ (by simpa only [enumerateDownset_length] using hi)]
    exact hseg.getElem (by simpa only [enumerateDownset_length] using hi)
  have hpRun := LightBlockSourcePreparation.meets (d := d+1) (μ := ν₁) C.prepare
    (occ := occ) (maps := maps) (candidates := candidates) (histL := histL) (histR := histR)
    (masks := masks) (n := downsetCap (J*(512*h)) cut) (coeff0 := coeff0) (coeff1 := coeff1)
    (rawLeft := rawLeft) (rawRight := rawRight) (flags := flags) (bitBase := bitBase)
    (rowOut := rowOut) (work := work) (outputOccurrences q) (BlockSourceTableLayout.sets h J cut)
    hw (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hmasks hc0 hc1
    hrawLeft hrawRight (by omega) hbits hrowOut hsPrep hwPrep hocc'
    hcover'.candidates hcover'.leftRows hcover'.rightRows hcover'.leftCounts hcover'.rightCounts hmaskRead
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hpRun _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hpRun ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightDownsetEnumerationSetup.time, LightDownsetEnumeration.time, LightSourcePreparation.time, LightSourceRetainedStages.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightDownsetEnumerationSetup.time, LightDownsetEnumeration.time, LightSourcePreparation.time, LightSourceRetainedStages.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightDownsetEnumerationSetup.time, LightDownsetEnumeration.time, LightSourcePreparation.time, LightSourceRetainedStages.time] <;> omega)
      on_goal -1 => (rintro r ν₂ ⟨rawL,rawR,flagL,flagR,kept₂⟩; try with_unfolding_none refine Ends.skip ?_))
  have keptPrep : Kept μ ν₂ masks := by
    intro x hx
    exact (kept₂ x (by omega)).trans (keptEnum x hx)
  have hhL : ∀ r < modulus h J,
      ν₂ (sourceHistL+r) = (LightBlockSourceRetainedStages.histogram p (modulus h J) 0 vL NL r : ℤ) := by
    intro r hr
    exact (keptPrep _ (by omega)).trans (hhistReadL r hr)
  have hlRun := LightBlockSourceRetainedStages.meets_left (d := d+1) (μ := ν₂) C.stages
    (N := NL) (raw := rawLeft) (flags := flags) (p := p) (table := sourceHistL)
    (base := baseL) (work := work) (cut := cut) (maskBase := maskBase)
    B b q vL eL hw (by omega) hcut (by omega) (by omega) (by omega) (by omega)
    (by omega) hsStages hwLeft hinputL hhL rawL flagL
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hlRun _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hlRun ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightDownsetEnumerationSetup.time, LightDownsetEnumeration.time, LightSourcePreparation.time, LightSourceRetainedStages.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightDownsetEnumerationSetup.time, LightDownsetEnumeration.time, LightSourcePreparation.time, LightSourceRetainedStages.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightDownsetEnumerationSetup.time, LightDownsetEnumeration.time, LightSourcePreparation.time, LightSourceRetainedStages.time] <;> omega)
      on_goal -1 => (rintro r ν₃ ⟨storedL,kept₃⟩; try with_unfolding_none refine Ends.skip ?_))
  have keptLeft : Kept μ ν₃ masks := by
    intro x hx
    exact (kept₃ x (by omega)).trans (keptPrep x hx)
  have hhR : ∀ r < modulus h J,
      ν₃ (sourceHistR+r) = (LightBlockSourceRetainedStages.histogram p (modulus h J) shift vR NR r : ℤ) := by
    intro r hr
    exact (keptLeft _ (by omega)).trans (hhistReadR r hr)
  have rawR' : ∀ i < downsetCap (J*(512*h)) cut,
      ν₃ (rawRight+i) = endpointRight (outputOccurrences q) (BlockSourceTableLayout.sets h J cut i) := by
    intro i hi
    exact (kept₃ _ (by omega)).trans (rawR i hi)
  have flagR' : ∀ i < downsetCap (J*(512*h)) cut,
      ν₃ (flags+downsetCap (J*(512*h)) cut+i) =
        (if RightAllowed (outputOccurrences q) (BlockSourceTableLayout.sets h J cut i) then 1 else 0 : ℕ) := by
    intro i hi
    exact (kept₃ _ (by omega)).trans (flagR i hi)
  have hrRun := LightBlockSourceRetainedStages.meets_right (d := d+1) (μ := ν₃) C.stages
    (N := NR) (raw := rawRight) (flags := flags+downsetCap (J*(512*h)) cut) (p := p)
    (table := sourceHistR) (base := baseR) (work := work) (cut := cut) (maskBase := maskBase)
    A a q vR eR hw (by omega) hcut (by omega) (by omega) (by omega) hbaseR
    (by omega) hsStages hwRight hinputR hhR rawR' flagR'
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hrRun _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hrRun ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightDownsetEnumerationSetup.time, LightDownsetEnumeration.time, LightSourcePreparation.time, LightSourceRetainedStages.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightDownsetEnumerationSetup.time, LightDownsetEnumeration.time, LightSourcePreparation.time, LightSourceRetainedStages.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightDownsetEnumerationSetup.time, LightDownsetEnumeration.time, LightSourcePreparation.time, LightSourceRetainedStages.time] <;> omega)
      on_goal -1 => (rintro r ν₄ ⟨storedR,kept₄⟩; try with_unfolding_none refine Ends.skip ?_))
  refine ⟨?_,storedR,?_⟩
  · intro j hj S hS
    have hr := subsetRank_lt hS
    have hmul := Nat.mul_le_mul_right (downsetCap (J*(512*h)) cut) (Nat.succ_le_succ hj)
    have haddr : LightZetaStages.stageBase baseL (downsetCap (J*(512*h)) cut) j+subsetRank S < baseR := by
      calc
        LightZetaStages.stageBase baseL (downsetCap (J*(512*h)) cut) j+subsetRank S
            < baseL+j*downsetCap (J*(512*h)) cut+downsetCap (J*(512*h)) cut :=
          Nat.add_lt_add_left hr _
        _ = baseL+(j+1)*downsetCap (J*(512*h)) cut := by ring
        _ ≤ baseL+(J*(512*h)+1)*downsetCap (J*(512*h)) cut := Nat.add_le_add_left hmul _
        _ ≤ baseR := hbaseL
    exact (kept₄ _ haddr).trans (storedL j hj S hS)
  · intro x hx
    exact (kept₄ x (by omega)).trans (keptLeft x hx)

end ThreeSum.LightBlockSourceRetainedHost
end

section
/-! unit: Submission.ThreeSum.LightBlockSourceBatchLayout (from Submission/Submission/ThreeSum/LightBlockSourceBatchLayout.lean) -/

/-!
# Packed retained source banks indexed by occurrence vectors

Each bank retains its compact masks, coefficients, endpoints, flags, and
both complete source-stage families. Shared temporary transform workspace
follows all banks. Two header cells per occurrence contain the stage bases.
This layout lets the next actual source call preserve every earlier bank.
-/

namespace ThreeSum.LightBlockSourceBatchLayout

open SubsetAddress LightZetaStages

def family (W cut : ℕ) : ℕ := (W+1)*downsetCap W cut
def stride (W cut : ℕ) : ℕ := 5*downsetCap W cut+2*W+2+2*family W cut
def banks (base count : ℕ) : ℕ := base+2*count
def slot (base count W cut i : ℕ) : ℕ := banks base count+i*stride W cut
def coeff0 (base count W cut i : ℕ) : ℕ := slot base count W cut i+downsetCap W cut
def coeff1 (base count W cut i : ℕ) : ℕ := coeff0 base count W cut i+W
def rawLeft (base count W cut i : ℕ) : ℕ := coeff1 base count W cut i+W
def rawRight (base count W cut i : ℕ) : ℕ := rawLeft base count W cut i+downsetCap W cut
def flags (base count W cut i : ℕ) : ℕ := rawRight base count W cut i+downsetCap W cut
def leftBase (base count W cut i : ℕ) : ℕ := flags base count W cut i+2*downsetCap W cut+2
def rightBase (base count W cut i : ℕ) : ℕ := leftBase base count W cut i+family W cut
def maskBase (base count W cut : ℕ) : ℕ := slot base count W cut count
def bitBase (base count W cut : ℕ) : ℕ := maskBase base count W cut+downsetCap W cut
def rowOut (base count W cut : ℕ) : ℕ := bitBase base count W cut+W
def work (base count W cut : ℕ) : ℕ := rowOut base count W cut+2

theorem banks_le_slot (base count W cut i : ℕ) : banks base count ≤ slot base count W cut i :=
  Nat.le_add_right _ _

theorem slot_mono (base count W cut : ℕ) : Monotone (slot base count W cut) := by
  intro i j hij
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hij) _

theorem left_ge_slot (base count W cut i : ℕ) :
    slot base count W cut i ≤ leftBase base count W cut i := by
  unfold leftBase flags rawRight rawLeft coeff1 coeff0
  omega

theorem right_ge_left (base count W cut i : ℕ) :
    leftBase base count W cut i ≤ rightBase base count W cut i := Nat.le_add_right _ _

theorem right_end (base count W cut i : ℕ) :
    rightBase base count W cut i+family W cut = slot base count W cut (i+1) := by
  unfold rightBase leftBase flags rawRight rawLeft coeff1 coeff0 slot stride
  ring

theorem right_end_le_masks {base count W cut i : ℕ} (hi : i < count) :
    rightBase base count W cut i+family W cut ≤ maskBase base count W cut := by
  rw [right_end]
  exact slot_mono base count W cut (by omega)

theorem slot_le_masks {base count W cut i : ℕ} (hi : i ≤ count) :
    slot base count W cut i ≤ maskBase base count W cut := slot_mono base count W cut hi

theorem banks_le_work (base count W cut : ℕ) : banks base count ≤ work base count W cut := by
  have hm := banks_le_slot base count W cut count
  unfold work rowOut bitBase maskBase
  omega

theorem slot_width_le_work {base count W cut i : ℕ} (hi : i < count) :
    slot base count W cut i+W ≤ work base count W cut := by
  have hr := right_end_le_masks (base := base) (W := W) (cut := cut) hi
  unfold rightBase leftBase flags rawRight rawLeft coeff1 coeff0 family at hr
  unfold work rowOut bitBase
  omega

theorem header_end_le_slot {base count W cut i : ℕ} (hi : i < count) :
    base+2*i+2 ≤ slot base count W cut i := by
  have hb := banks_le_slot base count W cut i
  unfold banks at hb
  omega

theorem masks_le_work (base count W cut : ℕ) :
    maskBase base count W cut ≤ work base count W cut := by
  unfold work rowOut bitBase
  omega

theorem addresses_le_work {base count W cut i : ℕ} (hi : i < count) :
    coeff0 base count W cut i ≤ work base count W cut ∧
    coeff1 base count W cut i ≤ work base count W cut ∧
    rawLeft base count W cut i ≤ work base count W cut ∧
    rawRight base count W cut i ≤ work base count W cut ∧
    flags base count W cut i ≤ work base count W cut ∧
    leftBase base count W cut i ≤ work base count W cut ∧
    rightBase base count W cut i ≤ work base count W cut := by
  have he := (right_end_le_masks hi).trans (masks_le_work base count W cut)
  unfold rightBase leftBase flags rawRight rawLeft coeff1 coeff0 at he ⊢
  omega

theorem stage_cell_lt_end {W cut base j : ℕ} {S : Finset (Fin W)}
    (hj : j ≤ W) (hS : S.card ≤ cut) :
    stageBase base (downsetCap W cut) j+subsetRank S < base+family W cut := by
  have hr := subsetRank_lt hS
  have hm := Nat.mul_le_mul_right (downsetCap W cut) (Nat.succ_le_succ hj)
  calc
    _ < base+j*downsetCap W cut+downsetCap W cut := Nat.add_lt_add_left hr _
    _ = base+(j+1)*downsetCap W cut := by ring
    _ ≤ base+(W+1)*downsetCap W cut := Nat.add_le_add_left hm _
    _ = _ := rfl

theorem left_cell_lt_next {base count W cut i j : ℕ} {S : Finset (Fin W)}
    (hj : j ≤ W) (hS : S.card ≤ cut) :
    stageBase (leftBase base count W cut i) (downsetCap W cut) j+subsetRank S <
      slot base count W cut (i+1) := by
  have hs := stage_cell_lt_end (base := leftBase base count W cut i) hj hS
  have he := right_end base count W cut i
  unfold rightBase at he
  omega

theorem right_cell_lt_next {base count W cut i j : ℕ} {S : Finset (Fin W)}
    (hj : j ≤ W) (hS : S.card ≤ cut) :
    stageBase (rightBase base count W cut i) (downsetCap W cut) j+subsetRank S <
      slot base count W cut (i+1) := by
  rw [← right_end]
  exact stage_cell_lt_end hj hS

theorem left_cell_lt_later {base count W cut i k j : ℕ} {S : Finset (Fin W)}
    (hik : i < k) (hj : j ≤ W) (hS : S.card ≤ cut) :
    stageBase (leftBase base count W cut i) (downsetCap W cut) j+subsetRank S <
      slot base count W cut k :=
  (left_cell_lt_next hj hS).trans_le (slot_mono base count W cut (by omega))

theorem right_cell_lt_later {base count W cut i k j : ℕ} {S : Finset (Fin W)}
    (hik : i < k) (hj : j ≤ W) (hS : S.card ≤ cut) :
    stageBase (rightBase base count W cut i) (downsetCap W cut) j+subsetRank S <
      slot base count W cut k :=
  (right_cell_lt_next hj hS).trans_le (slot_mono base count W cut (by omega))

theorem banks_le_left_cell (base count W cut i j : ℕ) (S : Finset (Fin W)) :
    banks base count ≤ stageBase (leftBase base count W cut i) (downsetCap W cut) j+subsetRank S := by
  have hs := (banks_le_slot base count W cut i).trans (left_ge_slot base count W cut i)
  unfold stageBase
  omega

theorem banks_le_right_cell (base count W cut i j : ℕ) (S : Finset (Fin W)) :
    banks base count ≤ stageBase (rightBase base count W cut i) (downsetCap W cut) j+subsetRank S := by
  have hs := ((banks_le_slot base count W cut i).trans
    (left_ge_slot base count W cut i)).trans (right_ge_left base count W cut i)
  unfold stageBase
  omega

end ThreeSum.LightBlockSourceBatchLayout
end

section
/-! unit: Submission.ThreeSum.LightBlockSourceBatchStep (from Submission/Submission/ThreeSum/LightBlockSourceBatchStep.lean) -/

/-!
# One actual retained source bank and its two pointer headers

The program computes the bank's addresses, constructs both original source
stage families from the shared histograms, and writes their two pointers.
Every earlier bank and every input before the header array is retained.
-/

namespace ThreeSum.LightBlockSourceBatchStep

open Light BlockEncoding GlobalEncoding BlockIndex BlockCoefficientRows
open SubsetAddress LocalCoverBounds BlockSourceEncoding

set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

/-- The first fourteen arguments are the original retained-host controls and
inputs. The remaining arguments are header base, compact capacity, bank count,
bank base, bank stride, shared scratch addresses, and the current bank index. -/
def body (pSource : ℕ) : Stmt :=
  (Stmt.seq (
  .set 24 ((Expr.op Op.add (v 17 ) ( (Expr.op Op.mul (v 23 ) ( v 18))))) ) (Stmt.seq (
  .set 25 ((Expr.op Op.add (v 24 ) ( v 15))) ) (Stmt.seq (
  .set 26 ((Expr.op Op.add (v 25 ) ( (Expr.op Op.mul (v 0 ) ( v 1))))) ) (Stmt.seq (
  .set 27 ((Expr.op Op.add (v 26 ) ( (Expr.op Op.mul (v 0 ) ( v 1))))) ) (Stmt.seq (
  .set 28 ((Expr.op Op.add (v 27 ) ( v 15))) ) (Stmt.seq (
  .set 29 ((Expr.op Op.add (v 28 ) ( v 15))) ) (Stmt.seq (
  .set 30 ((Expr.op Op.add (Expr.op Op.add (v 29 ) ( (Expr.op Op.mul (k 2 ) ( v 15)) )) ( k 2))) ) (Stmt.seq (
  .set 31 ((Expr.op Op.add (v 30 ) ( (Expr.op Op.mul (((Expr.op Op.add ((Expr.op Op.mul (v 0 ) ( v 1)) ) ( k 1))) ) ( v 15))))) ) (Stmt.seq (
  .call pSource [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,
    v 24,v 25,v 26,v 27,v 28,v 29,v 30,v 31,v 19,v 20,v 21,v 22] 32 ) (Stmt.seq (
  .store ((Expr.op Op.add (v 14 ) ( (Expr.op Op.mul (k 2 ) ( v 23))))) (v 30) ) (
  .store ((Expr.op Op.add (Expr.op Op.add (v 14 ) ( (Expr.op Op.mul (k 2 ) ( v 23)) )) ( k 1))) (v 31)
)))))))))))

def time (h J cut : ℕ) : ℕ := LightBlockSourceRetainedHost.time h J cut+500

structure Procs (P : Program) (pMain : ℕ) where
  pSource : ℕ
  source : LightBlockSourceRetainedHost.Procs P pSource
  main : P[pMain]? = some (body pSource)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem Procs.meets {β γ : Type*} [Fintype β] [Fintype γ] [DecidableEq β] [DecidableEq γ]
    {pMain : ℕ} (C : Procs P pMain)
    {μ : ℕ → ℤ} {h J cut p NL NR occ maps candidates histL histR sourceHistL sourceHistR
      base count i : ℕ} {shift : ℤ}
    (B : Finset β) (b : β → ℤ) (A : Finset γ) (a : γ → ℤ)
    (q : GlobalOutput h J) (vL vR : ℕ → ℤ) (eL : Fin NL ≃ B) (eR : Fin NR ≃ A)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+J*(512*h)+10 ≤ lim.depth)
    (hcut : cut ≤ J*(512*h)) (hi : i < count)
    (hocc : occ+J ≤ base) (hmaps : maps+2*(512*h)*scheduleSize h ≤ base)
    (hcandidates : candidates+scheduleSize h ≤ base)
    (hleft : histL+LightLocalCoverSchedule.rows h*localPrime h ≤ base)
    (hright : histR+LightLocalCoverSchedule.rows h*localPrime h ≤ base)
    (hsourceHistL : sourceHistL+modulus h J ≤ base)
    (hsourceHistR : sourceHistR+modulus h J ≤ base)
    (hspace : LightBlockSourceRetainedHost.space (LightBlockSourceBatchLayout.work base count (J*(512*h)) cut) h J ≤ lim.space)
    (hword : (LightBlockSourceRetainedHost.word NL NR h J : ℤ) ≤ lim.word)
    (hinputL : ∀ j : Fin NL, vL j.val = b (eL j))
    (hinputR : ∀ j : Fin NR, vR j.val = a (eR j))
    (hhistReadL : ∀ r < modulus h J,
      μ (sourceHistL+r) = (LightBlockSourceRetainedStages.histogram p (modulus h J) 0 vL NL r : ℤ))
    (hhistReadR : ∀ r < modulus h J,
      μ (sourceHistR+r) = (LightBlockSourceRetainedStages.histogram p (modulus h J) shift vR NR r : ℤ))
    (hoccRead : ∀ j < J, μ (occ+j) = (occurrenceIndices (outputOccurrences q) j : ℤ))
    (hcover : BlockSourceCoverInput.Input μ h maps candidates histL histR) :
    Meets lim P pMain d
      [J,512*h,h,localPrime h,localBucketCap h,cut,modulus h J,occ,maps,candidates,
        histL,histR,sourceHistL,sourceHistR,base,downsetCap (J*(512*h)) cut,count,
        LightBlockSourceBatchLayout.banks base count,LightBlockSourceBatchLayout.stride (J*(512*h)) cut,
        LightBlockSourceBatchLayout.maskBase base count (J*(512*h)) cut,LightBlockSourceBatchLayout.bitBase base count (J*(512*h)) cut,
        LightBlockSourceBatchLayout.rowOut base count (J*(512*h)) cut,LightBlockSourceBatchLayout.work base count (J*(512*h)) cut,i]
      μ (time h J cut) (fun _ ν =>
        LightZetaStages.StoredThrough ν (LightBlockSourceBatchLayout.leftBase base count (J*(512*h)) cut i) cut
          (BlockIndexedQuery.leftSource (p : ℤ) B b q) (J*(512*h)) ∧
        LightZetaStages.StoredThrough ν (LightBlockSourceBatchLayout.rightBase base count (J*(512*h)) cut i) cut
          (BlockIndexedQuery.rightSource (p : ℤ) shift A a q) (J*(512*h)) ∧
        ν (base+2*i) = (LightBlockSourceBatchLayout.leftBase base count (J*(512*h)) cut i : ℤ) ∧
        ν (base+2*i+1) = (LightBlockSourceBatchLayout.rightBase base count (J*(512*h)) cut i : ℤ) ∧
        KeptBut μ ν (LightBlockSourceBatchLayout.slot base count (J*(512*h)) cut i) (base+2*i) 2) := by
  have hs : LightBlockSourceBatchLayout.work base count (J*(512*h)) cut+(J*(512*h)+1) ≤ lim.space :=
    (le_max_left _ _).trans hspace
  have hwork : LightBlockSourceBatchLayout.work base count (J*(512*h)) cut ≤ lim.space := by omega
  have hslot := LightBlockSourceBatchLayout.slot_width_le_work (base := base) (W := J*(512*h)) (cut := cut) hi
  have hhead := LightBlockSourceBatchLayout.header_end_le_slot (base := base) (W := J*(512*h)) (cut := cut) hi
  have hbanks := LightBlockSourceBatchLayout.banks_le_slot base count (J*(512*h)) cut i
  have haddr := LightBlockSourceBatchLayout.addresses_le_work (base := base) (W := J*(512*h)) (cut := cut) hi
  have hwidth : (J : ℤ)*(512*(h : ℤ)) ≤ lim.word :=
    (by exact_mod_cast (show J*(512*h) ≤ lim.space by omega) :
      (J : ℤ)*(512*(h : ℤ)) ≤ lim.space).trans hw
  have hwidthNonneg : (0 : ℤ) ≤ (J : ℤ)*(512*(h : ℤ)) := by positivity
  have hwidthPlus : (J : ℤ)*(512*(h : ℤ))+1 ≤ lim.word :=
    (by exact_mod_cast (show J*(512*h)+1 ≤ lim.space by omega) :
      (J : ℤ)*(512*(h : ℤ))+1 ≤ lim.space).trans hw
  have hleftSpace : LightBlockSourceBatchLayout.leftBase base count (J*(512*h)) cut i ≤ lim.space := by omega
  have hrightSpace : LightBlockSourceBatchLayout.rightBase base count (J*(512*h)) cut i ≤ lim.space := by omega
  have hprodNat : i*LightBlockSourceBatchLayout.stride (J*(512*h)) cut ≤ lim.space := by
    unfold LightBlockSourceBatchLayout.slot at hslot
    omega
  have hprod : (i : ℤ)*(LightBlockSourceBatchLayout.stride (J*(512*h)) cut : ℤ) ≤ lim.word :=
    (by exact_mod_cast hprodNat :
      (i : ℤ)*(LightBlockSourceBatchLayout.stride (J*(512*h)) cut : ℤ) ≤ lim.space).trans hw
  have hprodNonneg : (0 : ℤ) ≤ (i : ℤ)*(LightBlockSourceBatchLayout.stride (J*(512*h)) cut : ℤ) := by positivity
  have htwocapNat : 2*downsetCap (J*(512*h)) cut ≤ lim.space := by
    unfold LightBlockSourceBatchLayout.leftBase at hleftSpace
    omega
  have htwocap : (2 : ℤ)*(downsetCap (J*(512*h)) cut : ℤ) ≤ lim.word :=
    (by exact_mod_cast htwocapNat : (2 : ℤ)*(downsetCap (J*(512*h)) cut : ℤ) ≤ lim.space).trans hw
  have hfamNat : (J*(512*h)+1)*downsetCap (J*(512*h)) cut ≤ lim.space := by
    unfold LightBlockSourceBatchLayout.rightBase LightBlockSourceBatchLayout.family at hrightSpace
    omega
  have hfam : ((J : ℤ)*(512*(h : ℤ))+1)*(downsetCap (J*(512*h)) cut : ℤ) ≤ lim.word :=
    (by exact_mod_cast hfamNat : ((J : ℤ)*(512*(h : ℤ))+1)*(downsetCap (J*(512*h)) cut : ℤ) ≤ lim.space).trans hw
  have hfamNonneg : (0 : ℤ) ≤ ((J : ℤ)*(512*(h : ℤ))+1)*(downsetCap (J*(512*h)) cut : ℤ) := by positivity
  have hbase : base ≤ LightBlockSourceBatchLayout.slot base count (J*(512*h)) cut i := by
    unfold LightBlockSourceBatchLayout.banks at hbanks
    omega
  have hs0 : LightBlockSourceBatchLayout.banks base count+
      i*LightBlockSourceBatchLayout.stride (J*(512*h)) cut ≤ lim.space := by
    unfold LightBlockSourceBatchLayout.slot at hslot
    omega
  have hs1 : LightBlockSourceBatchLayout.slot base count (J*(512*h)) cut i+
      downsetCap (J*(512*h)) cut ≤ lim.space := haddr.1.trans hwork
  have hs2 : LightBlockSourceBatchLayout.coeff0 base count (J*(512*h)) cut i+
      J*(512*h) ≤ lim.space := haddr.2.1.trans hwork
  have hs3 : LightBlockSourceBatchLayout.coeff1 base count (J*(512*h)) cut i+
      J*(512*h) ≤ lim.space := haddr.2.2.1.trans hwork
  have hs4 : LightBlockSourceBatchLayout.rawLeft base count (J*(512*h)) cut i+
      downsetCap (J*(512*h)) cut ≤ lim.space := haddr.2.2.2.1.trans hwork
  have hs5 : LightBlockSourceBatchLayout.rawRight base count (J*(512*h)) cut i+
      downsetCap (J*(512*h)) cut ≤ lim.space := haddr.2.2.2.2.1.trans hwork
  have hs6 : LightBlockSourceBatchLayout.flags base count (J*(512*h)) cut i+
      2*downsetCap (J*(512*h)) cut+2 ≤ lim.space := haddr.2.2.2.2.2.1.trans hwork
  have hs7 : LightBlockSourceBatchLayout.leftBase base count (J*(512*h)) cut i+
      (J*(512*h)+1)*downsetCap (J*(512*h)) cut ≤ lim.space := haddr.2.2.2.2.2.2.trans hwork
  have hs2Int : (LightBlockSourceBatchLayout.coeff0 base count (J*(512*h)) cut i : ℤ)+
      (J : ℤ)*(512*(h : ℤ)) ≤ lim.word := (by exact_mod_cast hs2 :
        (LightBlockSourceBatchLayout.coeff0 base count (J*(512*h)) cut i : ℤ)+
          (J : ℤ)*(512*(h : ℤ)) ≤ lim.space).trans hw
  have hs3Int : (LightBlockSourceBatchLayout.coeff1 base count (J*(512*h)) cut i : ℤ)+
      (J : ℤ)*(512*(h : ℤ)) ≤ lim.word := (by exact_mod_cast hs3 :
        (LightBlockSourceBatchLayout.coeff1 base count (J*(512*h)) cut i : ℤ)+
          (J : ℤ)*(512*(h : ℤ)) ≤ lim.space).trans hw
  have hs7Int : (LightBlockSourceBatchLayout.leftBase base count (J*(512*h)) cut i : ℤ)+
      ((J : ℤ)*(512*(h : ℤ))+1)*(downsetCap (J*(512*h)) cut : ℤ) ≤ lim.word :=
    (by exact_mod_cast hs7 : (LightBlockSourceBatchLayout.leftBase base count (J*(512*h)) cut i : ℤ)+
      ((J : ℤ)*(512*(h : ℤ))+1)*(downsetCap (J*(512*h)) cut : ℤ) ≤ lim.space).trans hw
  apply Meets.of_body C.main
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (LightBlockSourceBatchLayout.slot base count (J*(512*h)) cut i : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightBlockSourceBatchLayout.slot, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightBlockSourceBatchLayout.slot] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightBlockSourceBatchLayout.slot] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (LightBlockSourceBatchLayout.coeff0 base count (J*(512*h)) cut i : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightBlockSourceBatchLayout.coeff0, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightBlockSourceBatchLayout.coeff0] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightBlockSourceBatchLayout.coeff0] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (LightBlockSourceBatchLayout.coeff1 base count (J*(512*h)) cut i : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightBlockSourceBatchLayout.coeff1, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightBlockSourceBatchLayout.coeff1] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightBlockSourceBatchLayout.coeff1] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (LightBlockSourceBatchLayout.rawLeft base count (J*(512*h)) cut i : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightBlockSourceBatchLayout.rawLeft, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightBlockSourceBatchLayout.rawLeft] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightBlockSourceBatchLayout.rawLeft] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (LightBlockSourceBatchLayout.rawRight base count (J*(512*h)) cut i : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightBlockSourceBatchLayout.rawRight, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightBlockSourceBatchLayout.rawRight] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightBlockSourceBatchLayout.rawRight] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (LightBlockSourceBatchLayout.flags base count (J*(512*h)) cut i : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightBlockSourceBatchLayout.flags, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightBlockSourceBatchLayout.flags] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightBlockSourceBatchLayout.flags] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (LightBlockSourceBatchLayout.leftBase base count (J*(512*h)) cut i : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightBlockSourceBatchLayout.leftBase, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightBlockSourceBatchLayout.leftBase] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightBlockSourceBatchLayout.leftBase] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (LightBlockSourceBatchLayout.rightBase base count (J*(512*h)) cut i : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightBlockSourceBatchLayout.rightBase, LightBlockSourceBatchLayout.family, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightBlockSourceBatchLayout.rightBase, LightBlockSourceBatchLayout.family] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightBlockSourceBatchLayout.rightBase, LightBlockSourceBatchLayout.family] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  have hrun := C.source.meets (d := d+1) (μ := μ) (cut := cut) (p := p) (shift := shift)
    (occ := occ) (maps := maps) (candidates := candidates) (histL := histL) (histR := histR)
    (sourceHistL := sourceHistL) (sourceHistR := sourceHistR)
    (masks := LightBlockSourceBatchLayout.slot base count (J*(512*h)) cut i)
    (coeff0 := LightBlockSourceBatchLayout.coeff0 base count (J*(512*h)) cut i)
    (coeff1 := LightBlockSourceBatchLayout.coeff1 base count (J*(512*h)) cut i)
    (rawLeft := LightBlockSourceBatchLayout.rawLeft base count (J*(512*h)) cut i)
    (rawRight := LightBlockSourceBatchLayout.rawRight base count (J*(512*h)) cut i)
    (flags := LightBlockSourceBatchLayout.flags base count (J*(512*h)) cut i)
    (baseL := LightBlockSourceBatchLayout.leftBase base count (J*(512*h)) cut i)
    (baseR := LightBlockSourceBatchLayout.rightBase base count (J*(512*h)) cut i)
    (maskBase := LightBlockSourceBatchLayout.maskBase base count (J*(512*h)) cut)
    (bitBase := LightBlockSourceBatchLayout.bitBase base count (J*(512*h)) cut)
    (rowOut := LightBlockSourceBatchLayout.rowOut base count (J*(512*h)) cut)
    (work := LightBlockSourceBatchLayout.work base count (J*(512*h)) cut)
    B b A a q vL vR eL eR hw (by omega) hcut
    (hocc.trans hbase) (hmaps.trans hbase) (hcandidates.trans hbase)
    (hleft.trans hbase) (hright.trans hbase) (hsourceHistL.trans hbase) (hsourceHistR.trans hbase)
    le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl (LightBlockSourceBatchLayout.right_end_le_masks hi)
    le_rfl le_rfl le_rfl hspace hword hinputL hinputR hhistReadL hhistReadR hoccRead hcover
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hrun _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hrun ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro r ν ⟨storedL,storedR,kept⟩; try with_unfolding_none refine Ends.skip ?_))
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (base+2*i) (LightBlockSourceBatchLayout.leftBase base count (J*(512*h)) cut i : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (base+2*i+1) (LightBlockSourceBatchLayout.rightBase base count (J*(512*h)) cut i : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro j hj S hS
    have hb := LightBlockSourceBatchLayout.banks_le_left_cell base count (J*(512*h)) cut i j S
    unfold LightBlockSourceBatchLayout.banks at hb
    rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
    exact storedL j hj S hS
  · intro j hj S hS
    have hb := LightBlockSourceBatchLayout.banks_le_right_cell base count (J*(512*h)) cut i j S
    unfold LightBlockSourceBatchLayout.banks at hb
    rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
    exact storedR j hj S hS
  · rw [Function.update_of_ne (by omega),Function.update_self]
  · exact Function.update_self ..
  · intro x hx
    rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
    exact kept x hx.1

end ThreeSum.LightBlockSourceBatchStep
end

section
/-! unit: Submission.ThreeSum.LightWeightedEnumeration (from Submission/Submission/ThreeSum/LightWeightedEnumeration.lean) -/

/-!
# Output-sensitive enumeration with arbitrary nonnegative coordinate weights

The existing recursive machine body is checked under a second contract.
Each output is the sum of the selected coordinate weights and the initial
prefix. The time and number of outputs remain binomial in the number of
available coordinates, independent of the size of the ambient mask.
-/

namespace ThreeSum.LightWeightedEnumeration

open Light ThreeSum.SubsetAddress ThreeSum.LightSubsetAddress
open LightSubsetEnumeration (time work_pos)
open scoped BigOperators

variable {lim : Limits} {P : Program}

def total (weights : ℕ → ℕ) (L : ℕ) : ℕ := ∑ i ∈ Finset.range L, weights i

@[simp] theorem total_zero (weights : ℕ → ℕ) : total weights 0 = 0 := by
  simp [total]

@[simp] theorem total_succ (weights : ℕ → ℕ) (L : ℕ) :
    total weights (L+1) = total weights L+weights L := by
  simp [total,Finset.sum_range_succ]

def output (weights : ℕ → ℕ) : ℕ → ℕ → ℕ → List ℤ
  | _,0,pref => [pref]
  | 0,_+1,_ => []
  | L+1,k+1,pref =>
      if k+1 ≤ L+1 then
        output weights L (k+1) pref ++ output weights L k (pref+weights L)
      else []

@[simp] theorem output_length (weights : ℕ → ℕ) (L k pref : ℕ) :
    (output weights L k pref).length = L.choose k := by
  induction L generalizing k pref with
  | zero => cases k <;> simp [output]
  | succ L ih =>
    cases k with
    | zero => simp [output]
    | succ k =>
      by_cases h : k+1 ≤ L+1
      · simp [output,h,ih,Nat.choose_succ_succ,Nat.add_comm]
      · simp [output,h,Nat.choose_eq_zero_of_lt (by omega : L+1 < k+1)]

@[simp] theorem output_zero (weights : ℕ → ℕ) (L pref : ℕ) :
    output weights L 0 pref = [pref] := by
  cases L <;> rfl

theorem output_empty {weights : ℕ → ℕ} {L k : ℕ} (hk : L < k) (pref : ℕ) :
    output weights L k pref = [] := by
  apply List.eq_nil_of_length_eq_zero
  rw [output_length,Nat.choose_eq_zero_of_lt hk]

theorem output_succ {weights : ℕ → ℕ} {L k : ℕ} (hk : k+1 ≤ L+1) (pref : ℕ) :
    output weights (L+1) (k+1) pref =
      output weights L (k+1) pref ++ output weights L k (pref+weights L) := by
  simp [output,hk]

def Weights (μ : ℕ → ℤ) (base W : ℕ) (weights : ℕ → ℕ) : Prop :=
  ∀ i, i < W → μ (base+i) = (weights i : ℤ)

theorem meets {pEnum W powers U : ℕ} {weights : ℕ → ℕ}
    (hprog : P[pEnum]? = some (LightSubsetEnumeration.body pEnum))
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hspace : powers+(W+1) ≤ lim.space)
    (hword : (U : ℤ) ≤ lim.word) :
    ∀ L k pref dst : ℕ, ∀ μ : ℕ → ℤ,
      L ≤ W → k ≤ W+1 → pref+total weights L ≤ U →
      dst+L.choose k ≤ powers → Weights μ powers W weights →
      ∀ d, d+L ≤ lim.depth →
      Meets lim P pEnum d [L,k,pref,dst,powers] μ (time L k)
        (fun r μ' => r = (L.choose k : ℤ) ∧
          Seg μ' dst (output weights L k pref) ∧ SameOutside μ μ' dst (L.choose k)) := by
  intro L
  induction L with
  | zero =>
    intro k pref dst μ hL hk hprefix hdst hpowers d hd
    have htime : 150 ≤ 150*enumerationWork 0 k := Nat.mul_le_mul_left 150 (work_pos 0 k)
    have hprefNat : pref ≤ U := (Nat.le_add_right _ _).trans hprefix
    have hprefZ : (pref : ℤ) ≤ lim.word := by
      have hz : (pref : ℤ) ≤ (U : ℤ) := by exact_mod_cast hprefNat
      exact hz.trans hword
    cases k with
    | zero =>
      have hdspace : dst+1 ≤ lim.space := by simpa using hdst.trans (by omega)
      apply Meets.of_body hprog
      unfold LightSubsetEnumeration.body LightSubsetEnumeration.time
      refine Ends.iteLast (fun _ => ?_) (fun h => False.elim (by simpa using h))
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen dst (pref : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, enumerationWork, ]; first | omega | (ring_nf; omega)) | omega | (simp [enumerationWork] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, enumerationWork] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (1 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, enumerationWork, ]; first | omega | (ring_nf; omega)) | omega | (simp [enumerationWork] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, enumerationWork] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      refine ⟨rfl,?_,?_⟩
      · simp [output_zero,seg_cons]
      · intro a ha
        simp only [Nat.choose_zero_right] at ha
        change Function.update μ dst (pref : ℤ) a = _
        exact Function.update_of_ne (by omega) _ _
    | succ k =>
      apply Meets.of_body hprog
      unfold LightSubsetEnumeration.body LightSubsetEnumeration.time
      refine Ends.iteLast (fun h => False.elim (by simp at h <;> omega)) (fun _ => ?_)
      refine Ends.iteLast (fun _ => ?_) (fun h => False.elim (by simpa using h))
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, enumerationWork, ]; first | omega | (ring_nf; omega)) | omega | (simp [enumerationWork] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, enumerationWork] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      refine ⟨by simp, ?_, SameOutside.refl⟩
      rw [output_empty (weights := weights) (L := 0) (k := k+1) (by omega) pref]
      exact Seg.nil
  | succ L ih =>
    intro k pref dst μ hL hk hprefix hdst hpowers d hd
    have htime : 150 ≤ 150*enumerationWork (L+1) k :=
      Nat.mul_le_mul_left 150 (work_pos (L+1) k)
    have hLW : L ≤ W := by omega
    have hprefNat : pref ≤ U := (Nat.le_add_right _ _).trans hprefix
    have hprefZ : (pref : ℤ) ≤ lim.word := by
      have hz : (pref : ℤ) ≤ (U : ℤ) := by exact_mod_cast hprefNat
      exact hz.trans hword
    cases k with
    | zero =>
      have hdspace : dst+1 ≤ lim.space := by simpa using hdst.trans (by omega)
      apply Meets.of_body hprog
      unfold LightSubsetEnumeration.body LightSubsetEnumeration.time
      refine Ends.iteLast (fun _ => ?_) (fun h => False.elim (by simpa using h))
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen dst (pref : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, enumerationWork, ]; first | omega | (ring_nf; omega)) | omega | (simp [enumerationWork] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, enumerationWork] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (1 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, enumerationWork, ]; first | omega | (ring_nf; omega)) | omega | (simp [enumerationWork] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, enumerationWork] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      refine ⟨by simp,?_,?_⟩
      · simp [output_zero,seg_cons]
      · intro a ha
        simp only [Nat.choose_zero_right] at ha
        change Function.update μ dst (pref : ℤ) a = _
        exact Function.update_of_ne (by omega) _ _
    | succ k =>
      apply Meets.of_body hprog
      unfold LightSubsetEnumeration.body LightSubsetEnumeration.time
      refine Ends.iteLast (fun h => False.elim (by simp at h <;> omega)) (fun _ => ?_)
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.iteIffThen (((L+1 : ℕ) : ℤ) < ((k+1 : ℕ) : ℤ)) (fun hemptyZ => ?_) (fun hfullZ => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      all_goals repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      · have hempty : L+1 < k+1 := by exact_mod_cast hemptyZ
        have hnot : ¬ k+1 ≤ L+1 := by omega
        (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, enumerationWork, hnot, ]; first | omega | (ring_nf; omega)) | omega | (simp [enumerationWork, hnot] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, enumerationWork, hnot] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
        refine ⟨by simp [Nat.choose_eq_zero_of_lt hempty], ?_, SameOutside.refl⟩
        rw [output_empty (weights := weights) hempty pref]
        exact Seg.nil
      · have hfull : k+1 ≤ L+1 := by exact_mod_cast (le_of_not_gt hfullZ)
        have hchoose : (L+1).choose (k+1) = L.choose (k+1)+L.choose k := by
          rw [Nat.choose_succ_succ,Nat.add_comm]
        have hdst₀ : dst+L.choose (k+1) ≤ powers := by omega
        have hdst₁ : dst+L.choose (k+1)+L.choose k ≤ powers := by omega
        have hprefix₀ : pref+total weights L ≤ U := by
          rw [total_succ] at hprefix
          omega
        have hprefix₁ : pref+weights L+total weights L ≤ U := by
          rw [total_succ] at hprefix
          omega
        (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (L : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, enumerationWork, hfull, ]; first | omega | (ring_nf; omega)) | omega | (simp [enumerationWork, hfull] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, enumerationWork, hfull] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
        have hchild₀ := ih (k+1) pref dst μ hLW hk hprefix₀ hdst₀ hpowers (d+1) (by omega)
        (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hchild₀ _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hchild₀ ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time, enumerationWork, hfull, ]; first | omega | (ring_nf; omega)) | omega | (simp [time, enumerationWork, hfull] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, time, enumerationWork, hfull] <;> omega)
      on_goal -1 => (rintro n₀ μ₁ ⟨hn₀,hseg₀,hsame₀⟩; try with_unfolding_none refine Ends.skip ?_))
        have hpowers₁ : Weights μ₁ powers W weights := by
          intro i hi
          rw [hsame₀ (powers+i) (Or.inr (by omega))]
          exact hpowers i hi
        have hpowerRead := hpowers₁ L (by omega)
        have hargPrefix : (pref : ℤ)+μ₁ (powers+L) = ((pref+weights L : ℕ) : ℤ) := by
          rw [hpowerRead]
          push_cast
          rfl
        have hprefixArgBound : (pref : ℤ)+μ₁ (powers+L) ≤ lim.word := by
          rw [hargPrefix]
          have hb : pref+weights L ≤ U := by omega
          have hz : ((pref+weights L : ℕ) : ℤ) ≤ (U : ℤ) := by exact_mod_cast hb
          exact hz.trans hword
        have hreadNonneg : (0 : ℤ) ≤ μ₁ (powers+L) := by
          rw [hpowerRead]
          exact Int.natCast_nonneg _
        have hpowerEqInt : (weights L : ℤ) = μ₁ (powers+L) := by
          simpa using hpowerRead.symm
        have hpowerIntNonneg : (0 : ℤ) ≤ (weights L : ℤ) := Int.natCast_nonneg _
        have hprefixIntBound : (pref : ℤ)+(weights L : ℤ) ≤ lim.word := by
          rw [hpowerEqInt]
          exact hprefixArgBound
        have hchild₁ := ih k (pref+weights L) (dst+L.choose (k+1)) μ₁
          hLW (by omega) hprefix₁ hdst₁ hpowers₁ (d+1) (by omega)
        (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hchild₁ _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hchild₁ ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time, enumerationWork, hfull, hn₀, hargPrefix, ]; first | omega | (ring_nf; omega)) | omega | (simp [time, enumerationWork, hfull, hn₀, hargPrefix] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, time, enumerationWork, hfull, hn₀, hargPrefix] <;> omega)
      on_goal -1 => (rintro n₁ μ₂ ⟨hn₁,hseg₁,hsame₁⟩; try with_unfolding_none refine Ends.skip ?_))
        have htotalBound : ((L.choose (k+1)+L.choose k : ℕ) : ℤ) ≤ lim.word := by
          have hn : L.choose (k+1)+L.choose k ≤ lim.space := by omega
          have hz : ((L.choose (k+1)+L.choose k : ℕ) : ℤ) ≤ (lim.space : ℤ) := by
            exact_mod_cast hn
          exact hz.trans hw
        have hseg₀' : Seg μ₂ dst (output weights L (k+1) pref) :=
          hseg₀.of_sameOutside hsame₁ (Or.inl (by simp))
        (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (L.choose (k+1)+L.choose k : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time, enumerationWork, hfull, hn₀, hn₁, ]; first | omega | (ring_nf; omega)) | omega | (simp [time, enumerationWork, hfull, hn₀, hn₁] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, time, enumerationWork, hfull, hn₀, hn₁] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
        refine ⟨by simpa [hchoose],?_,?_⟩
        · rw [output_succ hfull,seg_append,output_length]
          exact ⟨hseg₀',hseg₁⟩
        · exact hsame₀.then hsame₁ (fun a ha => by
            rw [hchoose] at ha
            constructor <;> omega)

def program : Program := [LightSubsetEnumeration.body 0]

theorem program_meets {W powers U L k pref dst d : ℕ} {weights : ℕ → ℕ} {μ : ℕ → ℤ}
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hspace : powers+(W+1) ≤ lim.space)
    (hword : (U : ℤ) ≤ lim.word)
    (hL : L ≤ W) (hk : k ≤ W+1) (hprefix : pref+total weights L ≤ U)
    (hdst : dst+L.choose k ≤ powers) (hpowers : Weights μ powers W weights)
    (hd : d+L ≤ lim.depth) :
    Meets lim program 0 d [L,k,pref,dst,powers] μ (time L k)
      (fun r μ' => r = (L.choose k : ℤ) ∧
        Seg μ' dst (output weights L k pref) ∧ SameOutside μ μ' dst (L.choose k)) :=
  meets rfl hw hspace hword L k pref dst μ hL hk hprefix hdst hpowers d hd

end ThreeSum.LightWeightedEnumeration
end

section
/-! unit: Submission.ThreeSum.QueryCoordinates (from Submission/Submission/ThreeSum/QueryCoordinates.lean) -/

/-!
# Query-coordinate lists and weighted subset semantics

The coordinate list has one entry per set bit of the query. Its powers
form a compact weight table for the output-sensitive enumeration routine.
-/

namespace ThreeSum.QueryCoordinates

open Finset ThreeSum.SubsetAddress
open scoped BigOperators

/-- The selected coordinates among the first `j` scanned positions. -/
def positions {W : ℕ} (Q : Finset (Fin W)) (j : ℕ) : List ℕ :=
  (List.range j).filter fun i => i ∈ natPositions Q

@[simp] theorem positions_zero {W : ℕ} (Q : Finset (Fin W)) : positions Q 0 = [] := by
  simp [positions]

theorem positions_succ {W : ℕ} (Q : Finset (Fin W)) (j : ℕ) :
    positions Q (j+1) = positions Q j ++ if j ∈ natPositions Q then [j] else [] := by
  by_cases h : j ∈ natPositions Q <;> simp [positions,List.range_succ,List.filter_append,h]

@[simp] theorem mem_positions {W : ℕ} (Q : Finset (Fin W)) (j i : ℕ) :
    i ∈ positions Q j ↔ i < j ∧ i ∈ natPositions Q := by
  simp [positions]

theorem positions_nodup {W : ℕ} (Q : Finset (Fin W)) (j : ℕ) :
    (positions Q j).Nodup := List.nodup_range.filter _

theorem positions_length_le {W : ℕ} (Q : Finset (Fin W)) (j : ℕ) :
    (positions Q j).length ≤ j := by
  exact (List.length_filter_le _ _).trans_eq List.length_range

@[simp] theorem positions_toFinset {W : ℕ} (Q : Finset (Fin W)) :
    (positions Q W).toFinset = natPositions Q := by
  ext i
  simp only [List.mem_toFinset,mem_positions,and_iff_right_iff_imp]
  exact fun hi => Finset.mem_range.mp (natPositions_subset Q hi)

@[simp] theorem positions_length {W : ℕ} (Q : Finset (Fin W)) :
    (positions Q W).length = Q.card := by
  rw [← List.toFinset_card_of_nodup (positions_nodup Q W),positions_toFinset,natPositions_card]

def selectedPowers {W : ℕ} (Q : Finset (Fin W)) (j : ℕ) : List ℕ :=
  (positions Q j).map fun i => 2^i

@[simp] theorem selectedPowers_length {W : ℕ} (Q : Finset (Fin W)) (j : ℕ) :
    (selectedPowers Q j).length = (positions Q j).length := by simp [selectedPowers]

@[simp] theorem selectedPowers_zero {W : ℕ} (Q : Finset (Fin W)) :
    selectedPowers Q 0 = [] := by simp [selectedPowers]

theorem selectedPowers_succ {W : ℕ} (Q : Finset (Fin W)) (j : ℕ) :
    selectedPowers Q (j+1) =
      selectedPowers Q j ++ if j ∈ natPositions Q then [2^j] else [] := by
  rw [selectedPowers,positions_succ,List.map_append]
  split <;> simp [selectedPowers]

@[simp] theorem selectedPowers_sum {W : ℕ} (Q : Finset (Fin W)) :
    (selectedPowers Q W).sum = subsetMask Q := by
  rw [selectedPowers,← List.sum_toFinset _ (positions_nodup Q W),positions_toFinset]
  rfl

def weights {W : ℕ} (Q : Finset (Fin W)) (i : ℕ) : ℕ :=
  (selectedPowers Q W)[i]?.getD 0

theorem total_getD (xs : List ℕ) :
    LightWeightedEnumeration.total (fun i => xs[i]?.getD 0) xs.length = xs.sum := by
  unfold LightWeightedEnumeration.total
  rw [← Fin.sum_univ_eq_sum_range]
  simpa using Fin.sum_univ_getElem xs

@[simp] theorem total_weights {W : ℕ} (Q : Finset (Fin W)) :
    LightWeightedEnumeration.total (weights Q) Q.card = subsetMask Q := by
  rw [← positions_length Q,← selectedPowers_length Q W]
  exact (total_getD (selectedPowers Q W)).trans (selectedPowers_sum Q)

/-- Fixed-size sublists, interpreted as finite subsets. -/
def setLayer (xs : List ℕ) (k : ℕ) : List (Finset ℕ) :=
  (xs.sublistsLen k).map List.toFinset

@[simp] theorem setLayer_length (xs : List ℕ) (k : ℕ) :
    (setLayer xs k).length = xs.length.choose k := by
  simp [setLayer,List.length_sublistsLen]

theorem setLayer_nodup (xs : List ℕ) (hn : xs.Nodup) (k : ℕ) :
    (setLayer xs k).Nodup := by
  apply (List.nodup_sublistsLen k hn).map_on
  intro a ha b hb he
  have ha' := (List.mem_sublistsLen.mp ha).1
  have hb' := (List.mem_sublistsLen.mp hb).1
  apply (hn.perm_iff_eq_of_sublist ha' hb').mp
  exact List.perm_of_nodup_nodup_toFinset_eq (hn.sublist ha') (hn.sublist hb') he

theorem mem_setLayer (xs : List ℕ) (hn : xs.Nodup) (k : ℕ) (s : Finset ℕ) :
    s ∈ setLayer xs k ↔ s ⊆ xs.toFinset ∧ s.card = k := by
  constructor
  · rintro hs
    obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp hs
    obtain ⟨hys,hyk⟩ := List.mem_sublistsLen.mp hy
    refine ⟨?_,?_⟩
    · intro a ha
      exact List.mem_toFinset.mpr (hys.subset (List.mem_toFinset.mp ha))
    · rw [List.toFinset_card_of_nodup (hn.sublist hys),hyk]
  · rintro ⟨hs,hk⟩
    let ys := xs.filter fun i => i ∈ s
    have he : ys.toFinset = s := by
      ext i
      simp only [ys,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
      exact ⟨fun h => h.2,fun hi => ⟨List.mem_toFinset.mp (hs hi),hi⟩⟩
    apply List.mem_map.mpr
    refine ⟨ys,List.mem_sublistsLen.mpr ⟨List.filter_sublist,?_⟩,he⟩
    rw [← List.toFinset_card_of_nodup (hn.filter _),he,hk]

theorem output_eq_sublists (weight : ℕ → ℕ) (L k pref : ℕ) :
    LightWeightedEnumeration.output weight L k pref =
      (((List.range L).reverse).sublistsLen k).map
        (fun xs => ((pref+(xs.map weight).sum : ℕ) : ℤ)) := by
  induction L generalizing k pref with
  | zero => cases k <;> simp [LightWeightedEnumeration.output]
  | succ L ih =>
    cases k with
    | zero => simp [LightWeightedEnumeration.output]
    | succ k =>
      by_cases hk : k+1 ≤ L+1
      · rw [LightWeightedEnumeration.output_succ hk,ih,ih]
        simp [List.range_succ,List.reverse_append,List.sublistsLen_succ_cons,
          List.map_append,List.map_map,Function.comp_def,Nat.add_assoc]
      · rw [LightWeightedEnumeration.output_empty (by omega),List.sublistsLen_of_length_lt]
        · rfl
        · simp only [List.length_reverse,List.length_range]; omega

theorem output_congr {w v : ℕ → ℕ} {L : ℕ}
    (h : ∀ i, i < L → w i = v i) (k pref : ℕ) :
    LightWeightedEnumeration.output w L k pref =
      LightWeightedEnumeration.output v L k pref := by
  induction L generalizing k pref with
  | zero => cases k <;> rfl
  | succ L ih =>
    have hl : ∀ i, i < L → w i = v i := fun i hi => h i (by omega)
    have hh := h L (by omega)
    cases k with
    | zero => rfl
    | succ k => simp [LightWeightedEnumeration.output,ih hl,hh]

theorem sublistsLen_map (f : ℕ → ℕ) (xs : List ℕ) (k : ℕ) :
    (xs.map f).sublistsLen k = (xs.sublistsLen k).map (List.map f) := by
  induction xs generalizing k with
  | nil => cases k <;> simp
  | cons x xs ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp [List.sublistsLen_succ_cons,ih,List.map_append,List.map_map,Function.comp_def]

theorem map_range_getD (xs : List ℕ) :
    (List.range xs.length).map (fun i => xs[i]?.getD 0) = xs := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp [List.getElem?_eq_getElem,hi']

theorem output_coordinates (xs : List ℕ) (k pref : ℕ) :
    LightWeightedEnumeration.output (fun i => (xs.map fun a => 2^a)[i]?.getD 0)
        xs.length k pref =
      ((xs.reverse).sublistsLen k).map
        (fun ys => ((pref+(ys.map fun a => 2^a).sum : ℕ) : ℤ)) := by
  have hw : ∀ i, i < xs.length →
      (xs.map fun a => 2^a)[i]?.getD 0 = 2^(xs[i]?.getD 0) := by
    intro i hi
    simp [List.getElem?_eq_getElem,hi]
  rw [output_congr hw,output_eq_sublists]
  have hr : xs.reverse = ((List.range xs.length).reverse).map (fun i => xs[i]?.getD 0) := by
    rw [List.map_reverse,map_range_getD]
  rw [hr,sublistsLen_map,List.map_map]
  simp only [List.map_map,Function.comp_def]

def missingSets {W : ℕ} (Q : Finset (Fin W)) (k : ℕ) : List (Finset (Fin W)) :=
  (setLayer (positions Q W).reverse k).map fun s => MaskDecode.decode W (maskOf s)

theorem decode_maskOf {W : ℕ} {s : Finset ℕ} (hs : s ⊆ range W) :
    natPositions (MaskDecode.decode W (maskOf s)) = s := by
  apply maskOf_injective
  exact MaskDecode.subsetMask_decode (maskOf_isMask hs).1

theorem missingSets_mem {W : ℕ} (Q U : Finset (Fin W)) (k : ℕ) :
    U ∈ missingSets Q k ↔ U ⊆ Q ∧ U.card = k := by
  have hn := (List.nodup_reverse.mpr (positions_nodup Q W))
  constructor
  · intro hu
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hu
    have hset := (mem_setLayer _ hn _ _).mp hs
    rw [List.toFinset_reverse,positions_toFinset] at hset
    have hr : s ⊆ range W := hset.1.trans (natPositions_subset Q)
    have he := decode_maskOf hr
    refine ⟨?_,?_⟩
    · intro a ha
      have hp : a.val ∈ s := by
        rw [← he]
        exact Finset.mem_map.mpr ⟨a,ha,rfl⟩
      obtain ⟨b,hb,hba⟩ := Finset.mem_map.mp (hset.1 hp)
      exact (Fin.ext hba : b = a) ▸ hb
    · rw [← natPositions_card,he,hset.2]
  · rintro ⟨hU,hk⟩
    apply List.mem_map.mpr
    refine ⟨natPositions U,?_,MaskDecode.decode_subsetMask U⟩
    apply (mem_setLayer _ hn _ _).mpr
    rw [List.toFinset_reverse,positions_toFinset,natPositions_card]
    exact ⟨Finset.map_subset_map.mpr hU,hk⟩

theorem missingSets_nodup {W : ℕ} (Q : Finset (Fin W)) (k : ℕ) :
    (missingSets Q k).Nodup := by
  unfold missingSets
  apply (setLayer_nodup _ (List.nodup_reverse.mpr (positions_nodup Q W)) k).map_on
  intro a ha b hb he
  have has := (mem_setLayer _ (List.nodup_reverse.mpr (positions_nodup Q W)) _ _).mp ha
  have hbs := (mem_setLayer _ (List.nodup_reverse.mpr (positions_nodup Q W)) _ _).mp hb
  rw [List.toFinset_reverse,positions_toFinset] at has hbs
  have h := congrArg natPositions he
  rw [decode_maskOf (has.1.trans (natPositions_subset Q)),
      decode_maskOf (hbs.1.trans (natPositions_subset Q))] at h
  exact h

@[simp] theorem missingSets_length {W : ℕ} (Q : Finset (Fin W)) (k : ℕ) :
    (missingSets Q k).length = Q.card.choose k := by
  simp [missingSets]

theorem output_missingSets {W : ℕ} (Q : Finset (Fin W)) (k : ℕ) :
    LightWeightedEnumeration.output (weights Q) Q.card k 0 =
      ((missingSets Q k).map subsetMask).map Nat.cast := by
  rw [← positions_length Q]
  change LightWeightedEnumeration.output
    (fun i => ((positions Q W).map fun a => 2^a)[i]?.getD 0)
    (positions Q W).length k 0 = _
  rw [output_coordinates]
  simp only [missingSets,setLayer,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro ys hy
  have hs := (List.mem_sublistsLen.mp hy).1
  have hn := (List.nodup_reverse.mpr (positions_nodup Q W)).sublist hs
  have hb : ys.toFinset ⊆ range W := by
    intro a ha
    have hm := hs.subset (List.mem_toFinset.mp ha)
    have hq : a ∈ natPositions Q := (mem_positions Q W a).mp (List.mem_reverse.mp hm) |>.2
    exact natPositions_subset Q hq
  rw [MaskDecode.subsetMask_decode (maskOf_isMask hb).1]
  simp only [Nat.zero_add]
  congr 1
  exact (List.sum_toFinset (fun a => 2^a) hn).symm

end ThreeSum.QueryCoordinates
end

section
/-! unit: Submission.ThreeSum.SignedLeaf (from Submission/Submission/ThreeSum/SignedLeaf.lean) -/

/-!
# Signed leaf weights and the explicit part of sparse queries

The alternating sign is separated from the query cardinality, allowing
the same leaf weights to be used in stored boxes and direct leaf reads.
-/

namespace ThreeSum.SignedLeaf

open Finset ThreeSum.SubsetAddress
open scoped BigOperators

/-- Union of disjoint coordinate masks is ordinary integer addition. -/
theorem subsetMask_disjoint_union {W : ℕ} (A B : Finset (Fin W)) (hd : Disjoint A B) :
    subsetMask (A ∪ B) = subsetMask A+subsetMask B := by
  simp only [MaskDifference.subsetMask_sum,Finset.sum_union hd]

def value {W : ℕ} (f g : Finset (Fin W) → ℤ) (stage : ℕ)
    (preL preR S : Finset (Fin W)) : ℤ :=
  (-1 : ℤ)^S.card *
    (SubsetStages.stageValue f stage (preL ∪ S)*SubsetStages.stageValue g stage (preR ∪ S))

theorem abs_value_le {W cut B C : ℕ} (f g : Finset (Fin W) → ℤ)
    (stage : ℕ) (preL preR S : Finset (Fin W))
    (hstage : stage ≤ W) (hL : (preL ∪ S).card ≤ cut) (hR : (preR ∪ S).card ≤ cut)
    (hf : ∀ T, T.card ≤ cut → |f T| ≤ B)
    (hg : ∀ T, T.card ≤ cut → |g T| ≤ C) :
    |value f g stage preL preR S| ≤ (((2^stage*B)*(2^stage*C) : ℕ) : ℤ) := by
  rw [value,abs_mul,abs_neg_one_pow,one_mul,abs_mul]
  have h₁ := SubsetStages.stageValue_abs_le f hf stage hstage (preL ∪ S) hL
  have h₂ := SubsetStages.stageValue_abs_le g hg stage hstage (preR ∪ S) hR
  simpa only [Nat.cast_mul] using mul_le_mul h₁ h₂ (abs_nonneg _) (Int.natCast_nonneg _)

theorem neg_one_pow_sub {a b : ℕ} (h : b ≤ a) :
    (-1 : ℤ)^(a-b) = (-1 : ℤ)^a*(-1 : ℤ)^b := by
  have ha : a = (a-b)+b := by omega
  rw [ha,pow_add,mul_assoc,← pow_add]
  have hb : b+b = 2*b := by omega
  rw [hb,pow_mul]
  norm_num

theorem mobius_eq_signed_sum {W : ℕ} (f g : Finset (Fin W) → ℤ)
    (stage : ℕ) (preL preR Q : Finset (Fin W)) :
    Subset.mobius
      (fun S => SubsetStages.stageValue f stage (preL ∪ S)*
        SubsetStages.stageValue g stage (preR ∪ S)) Q =
      (-1 : ℤ)^Q.card * ∑ S ∈ Q.powerset, value f g stage preL preR S := by
  rw [Subset.mobius,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  rw [neg_one_pow_sub (Finset.card_le_card (Finset.mem_powerset.mp hS)),value]
  ring

/-- Missing sets in all layers strictly below `t`. -/
def explicitMissing {W : ℕ} (Q : Finset (Fin W)) (t : ℕ) : List (Finset (Fin W)) :=
  (List.range t).flatMap (QueryCoordinates.missingSets Q)

def explicitLeaves {W : ℕ} (Q : Finset (Fin W)) (t : ℕ) : List (Finset (Fin W)) :=
  (explicitMissing Q t).map fun U => Q \ U

@[simp] theorem mem_explicitMissing {W : ℕ} (Q U : Finset (Fin W)) (t : ℕ) :
    U ∈ explicitMissing Q t ↔ U ⊆ Q ∧ U.card < t := by
  simp only [explicitMissing,List.mem_flatMap,List.mem_range,QueryCoordinates.missingSets_mem]
  constructor
  · rintro ⟨j,hj,hU,hcard⟩
    exact ⟨hU,by omega⟩
  · rintro ⟨hU,ht⟩
    exact ⟨U.card,ht,hU,rfl⟩

theorem explicitMissing_nodup {W : ℕ} (Q : Finset (Fin W)) (t : ℕ) :
    (explicitMissing Q t).Nodup := by
  rw [explicitMissing,List.nodup_flatMap]
  constructor
  · intro j hj
    exact QueryCoordinates.missingSets_nodup Q j
  · refine (List.nodup_range (n := t)).imp ?_
    intro a b hab
    apply List.disjoint_left.mpr
    intro U hU hV
    have h₁ := (QueryCoordinates.missingSets_mem Q U a).mp hU
    have h₂ := (QueryCoordinates.missingSets_mem Q U b).mp hV
    omega

theorem explicitLeaves_nodup {W : ℕ} (Q : Finset (Fin W)) (t : ℕ) :
    (explicitLeaves Q t).Nodup := by
  apply (explicitMissing_nodup Q t).map_on
  intro A hA B hB he
  have ha := (mem_explicitMissing Q A t).mp hA
  have hb := (mem_explicitMissing Q B t).mp hB
  have hh := congrArg (fun U => Q \ U) he
  rwa [Finset.sdiff_sdiff_eq_self ha.1,Finset.sdiff_sdiff_eq_self hb.1] at hh

theorem mem_explicitLeaves {W : ℕ} (Q S : Finset (Fin W)) (t : ℕ) :
    S ∈ explicitLeaves Q t ↔ S ⊆ Q ∧ (Q \ S).card < t := by
  constructor
  · intro h
    obtain ⟨U,hU,rfl⟩ := List.mem_map.mp h
    have hu := (mem_explicitMissing Q U t).mp hU
    exact ⟨Finset.sdiff_subset,by rw [Finset.sdiff_sdiff_eq_self hu.1]; exact hu.2⟩
  · rintro ⟨hS,ht⟩
    exact List.mem_map.mpr ⟨Q \ S,(mem_explicitMissing Q _ t).mpr ⟨Finset.sdiff_subset,ht⟩,
      Finset.sdiff_sdiff_eq_self hS⟩

end ThreeSum.SignedLeaf
end

section
/-! unit: Submission.ThreeSum.SparseBoxes (from Submission/Submission/ThreeSum/SparseBoxes.lean) -/

/-!
# Finite sparse-query boxes

The largest-missing-element partition and the reusable box recurrence are proved
here as exact finite identities.  The accompanying cardinalities concern the
actual canonical box family, not the family of all arbitrary free-coordinate
subsets.
-/

namespace ThreeSum.SparseBoxes

open scoped BigOperators

variable {α : Type*} [LinearOrder α]

/-- A deterministic selection of the `t` largest elements, by successive maxima. -/
def largest : ℕ → Finset α → Finset α
  | 0, _ => ∅
  | t + 1, m =>
      if hm : m.Nonempty then
        insert (m.max' hm) (largest t (m.erase (m.max' hm)))
      else ∅

/-- A selected set consists of exactly the `t` largest elements of `m`. -/
def IsLargest (t : ℕ) (m u : Finset α) : Prop :=
  u ⊆ m ∧ u.card = t ∧ ∀ a ∈ u, ∀ b ∈ m, b ∉ u → b < a

theorem largest_spec (t : ℕ) (m : Finset α) (h : t ≤ m.card) :
    IsLargest t m (largest t m) := by
  induction t generalizing m with
  | zero => simp [largest, IsLargest]
  | succ t ih =>
      have hm : m.Nonempty := Finset.card_pos.mp (by omega)
      let a := m.max' hm
      have ha : a ∈ m := Finset.max'_mem m hm
      have hcard : (m.erase a).card = m.card - 1 := Finset.card_erase_of_mem ha
      have ht : t ≤ (m.erase a).card := by omega
      obtain ⟨hsub, hsize, horder⟩ := ih (m.erase a) ht
      have hnot : a ∉ largest t (m.erase a) := by
        intro hx
        exact Finset.notMem_erase a m (hsub hx)
      simp only [largest, dif_pos hm]
      change IsLargest (t + 1) m (insert a (largest t (m.erase a)))
      refine ⟨Finset.insert_subset ha (hsub.trans (Finset.erase_subset a m)), ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hnot, hsize]
      · intro u hu x hx hnx
        have hxa : x ≠ a := by
          intro he
          apply hnx
          simp [he]
        have hxe : x ∈ m.erase a := Finset.mem_erase.mpr ⟨hxa, hx⟩
        rcases Finset.mem_insert.mp hu with hua | hut
        · subst u
          exact Finset.lt_max'_of_mem_erase_max' m hm hxe
        · apply horder u hut x hxe
          intro hxt
          exact hnx (Finset.mem_insert_of_mem hxt)

theorem IsLargest.unique {t : ℕ} {m u v : Finset α}
    (hu : IsLargest t m u) (hv : IsLargest t m v) : u = v := by
  obtain ⟨hum, huc, huo⟩ := hu
  obtain ⟨hvm, hvc, hvo⟩ := hv
  apply Finset.eq_of_subset_of_card_le
  · intro a hau
    by_contra hav
    have hex : ∃ b ∈ v, b ∉ u := by
      by_contra hn
      push Not at hn
      have he : v = u := Finset.eq_of_subset_of_card_le hn (by omega)
      exact hav (he.symm ▸ hau)
    obtain ⟨b, hbv, hbu⟩ := hex
    exact (lt_asymm (huo a hau b (hvm hbv) hbu)) (hvo b hbv a (hum hau) hav)
  · omega

/-- A box contains exactly the subsets between its required and allowed sets. -/
def BoxMember (flags free leaf : Finset α) : Prop :=
  leaf ⊆ flags ∧ flags \ free ⊆ leaf

/-- For a query set and a proposed largest-missing set, free positions lie below
every chosen missing position. -/
def queryFree (q u : Finset α) : Finset α :=
  (q \ u).filter (fun x => ∀ y ∈ u, x < y)

def QueryBox (q u leaf : Finset α) : Prop :=
  BoxMember (q \ u) (queryFree q u) leaf

theorem queryFree_eq_filter_min (q u : Finset α) (hu : u.Nonempty) :
    queryFree q u = (q \ u).filter (fun x => x < u.min' hu) := by
  ext x
  simp only [queryFree, Finset.mem_filter]
  constructor
  · rintro ⟨hx, ho⟩
    exact ⟨hx, ho _ (Finset.min'_mem u hu)⟩
  · rintro ⟨hx, ho⟩
    refine ⟨hx, ?_⟩
    intro y hy
    exact ho.trans_le (Finset.min'_le u y hy)

theorem queryBox_iff_separator (q u leaf : Finset α) (huq : u ⊆ q) :
    QueryBox q u leaf ↔
      leaf ⊆ q ∧ u ⊆ q \ leaf ∧
        ∀ a ∈ u, ∀ x ∈ q \ leaf, x ∉ u → x < a := by
  constructor
  · rintro ⟨hleaf, hrequired⟩
    refine ⟨hleaf.trans Finset.sdiff_subset, ?_, ?_⟩
    · intro a hau
      refine Finset.mem_sdiff.mpr ⟨huq hau, ?_⟩
      intro hal
      exact (Finset.mem_sdiff.mp (hleaf hal)).2 hau
    · intro a hau x hxm hxu
      have hxf : x ∈ q \ u :=
        Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hxm).1, hxu⟩
      have hxFree : x ∈ queryFree q u := by
        by_contra hn
        have hxl := hrequired (Finset.mem_sdiff.mpr ⟨hxf, hn⟩)
        exact (Finset.mem_sdiff.mp hxm).2 hxl
      exact (Finset.mem_filter.mp hxFree).2 a hau
  · rintro ⟨hlq, hum, ho⟩
    refine ⟨?_, ?_⟩
    · intro x hxl
      refine Finset.mem_sdiff.mpr ⟨hlq hxl, ?_⟩
      intro hxu
      exact (Finset.mem_sdiff.mp (hum hxu)).2 hxl
    · intro x hx
      obtain ⟨hxf, hxn⟩ := Finset.mem_sdiff.mp hx
      by_contra hxl
      apply hxn
      apply Finset.mem_filter.mpr
      refine ⟨hxf, ?_⟩
      intro a hau
      exact ho a hau x
        (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hxf).1, hxl⟩)
        (Finset.mem_sdiff.mp hxf).2

theorem queryBox_iff_isLargest (q u leaf : Finset α) (t : ℕ)
    (huq : u ⊆ q) (huc : u.card = t) (hlq : leaf ⊆ q) :
    QueryBox q u leaf ↔ IsLargest t (q \ leaf) u := by
  rw [queryBox_iff_separator q u leaf huq]
  simp only [IsLargest, huc, true_and, and_true]
  exact and_iff_right hlq

/-- Every leaf with at least `t` missing coordinates belongs to exactly one
query box, namely the one indexed by its largest `t` missing coordinates. -/
theorem queryBox_partition (q leaf : Finset α) (t : ℕ) (hlq : leaf ⊆ q)
    (ht : t ≤ (q \ leaf).card) :
    ∃! u, u ∈ q.powersetCard t ∧ QueryBox q u leaf := by
  let u := largest t (q \ leaf)
  have hs := largest_spec t (q \ leaf) ht
  have huq : u ⊆ q := hs.1.trans Finset.sdiff_subset
  refine ⟨u, ⟨Finset.mem_powersetCard.mpr ⟨huq, hs.2.1⟩, ?_⟩, ?_⟩
  · exact (queryBox_iff_isLargest q u leaf t huq hs.2.1 hlq).mpr hs
  · intro v hv
    obtain ⟨hvq, hvc⟩ := Finset.mem_powersetCard.mp hv.1
    exact IsLargest.unique
      ((queryBox_iff_isLargest q v leaf t hvq hvc hlq).mp hv.2) hs

/-- Leaves with fewer than `t` missing coordinates occur in no query box. -/
theorem no_queryBox_of_few_missing (q leaf u : Finset α) (t : ℕ)
    (hu : u ∈ q.powersetCard t) (hsmall : (q \ leaf).card < t) :
    ¬ QueryBox q u leaf := by
  intro hb
  obtain ⟨huq, huc⟩ := Finset.mem_powersetCard.mp hu
  have hsub := ((queryBox_iff_separator q u leaf huq).mp hb).2.1
  have hc := Finset.card_le_card hsub
  omega

/-! ## Canonical free prefixes and the finite preprocessing family -/

/-- Free coordinates form an initial segment of the flagged coordinates. -/
def IsInitial (flags free : Finset α) : Prop :=
  free ⊆ flags ∧ ∀ a ∈ free, ∀ b ∈ flags, b < a → b ∈ free

/-- The deterministic initial segment of the indicated size. -/
def smallest (t : ℕ) (flags : Finset α) : Finset α :=
  @largest (OrderDual α) _ t flags

theorem smallest_spec (t : ℕ) (flags : Finset α) (h : t ≤ flags.card) :
    smallest t flags ⊆ flags ∧ (smallest t flags).card = t ∧
      IsInitial flags (smallest t flags) := by
  have hs := @largest_spec (OrderDual α) _ t flags h
  refine ⟨hs.1, hs.2.1, hs.1, ?_⟩
  intro a ha b hb hba
  by_contra hbn
  have hab : a < b := hs.2.2 a ha b hb hbn
  exact (lt_asymm hba) hab

theorem IsInitial.unique {flags u v : Finset α}
    (hu : IsInitial flags u) (hv : IsInitial flags v) (hc : u.card = v.card) :
    u = v := by
  apply Finset.eq_of_subset_of_card_le
  · intro a hau
    by_contra hav
    have hex : ∃ b ∈ v, b ∉ u := by
      by_contra hn
      push Not at hn
      have he : v = u := Finset.eq_of_subset_of_card_le hn (by omega)
      exact hav (he.symm ▸ hau)
    obtain ⟨b, hbv, hbu⟩ := hex
    rcases lt_trichotomy a b with hab | hab | hba
    · exact hav (hv.2 b hbv a (hu.1 hau) hab)
    · subst b
      exact hbu hau
    · exact hbu (hu.2 a hau b (hv.1 hbv) hba)
  · omega

/-- Thus a canonical free set is encoded solely by its cardinality. -/
theorem IsInitial.eq_smallest {flags free : Finset α}
    (h : IsInitial flags free) : free = smallest free.card flags := by
  have hs := smallest_spec free.card flags (Finset.card_le_card h.1)
  exact h.unique hs.2.2 hs.2.1.symm

theorem queryFree_initial (q u : Finset α) :
    IsInitial (q \ u) (queryFree q u) := by
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro a ha b hb hba
  refine Finset.mem_filter.mpr ⟨hb, ?_⟩
  intro x hx
  exact hba.trans ((Finset.mem_filter.mp ha).2 x hx)

/-- Removing the greatest free coordinate preserves the canonical-family
condition in the included child. -/
theorem IsInitial.erase_max_included {flags free : Finset α}
    (h : IsInitial flags free) (hn : free.Nonempty) :
    IsInitial flags (free.erase (free.max' hn)) := by
  let a := free.max' hn
  refine ⟨(Finset.erase_subset a free).trans h.1, ?_⟩
  intro x hx y hy hyx
  have hxf := Finset.mem_of_mem_erase hx
  have hyf := h.2 x hxf y hy hyx
  have hya : y ≠ a := by
    intro he
    subst y
    have hxa : x ≤ a := Finset.le_max' free x hxf
    exact (not_lt_of_ge hxa) hyx
  exact Finset.mem_erase.mpr ⟨hya, hyf⟩

/-- The excluded child removes that same coordinate from its flags. -/
theorem IsInitial.erase_max_excluded {flags free : Finset α}
    (h : IsInitial flags free) (hn : free.Nonempty) :
    IsInitial (flags.erase (free.max' hn)) (free.erase (free.max' hn)) := by
  let a := free.max' hn
  refine ⟨Finset.erase_subset_erase a h.1, ?_⟩
  intro x hx y hy hyx
  exact Finset.mem_erase.mpr
    ⟨(Finset.mem_erase.mp hy).1,
      h.2 x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hyx⟩

/-- Enumerate only the relevant cardinality layers of subsets. -/
def boundedSubsets (ambient : Finset α) (cut : ℕ) : Finset (Finset α) :=
  (Finset.range (cut + 1)).biUnion (fun j => ambient.powersetCard j)

theorem mem_boundedSubsets (ambient s : Finset α) (cut : ℕ) :
    s ∈ boundedSubsets ambient cut ↔ s ⊆ ambient ∧ s.card ≤ cut := by
  simp only [boundedSubsets, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
  constructor
  · rintro ⟨j, hj, hs, hc⟩
    exact ⟨hs, by omega⟩
  · rintro ⟨hs, hc⟩
    exact ⟨s.card, by omega, hs, rfl⟩

theorem boundedSubsets_eq_filter (ambient : Finset α) (cut : ℕ) :
    boundedSubsets ambient cut = ambient.powerset.filter (fun s => s.card ≤ cut) := by
  ext s
  simp only [mem_boundedSubsets, Finset.mem_filter, Finset.mem_powerset]

/-- Actual record indices: a flagged set of at most `cut` elements, and an
integer from zero to its size. Its free set is constructed by `smallest`. -/
def records (ambient : Finset α) (cut : ℕ) :
    Finset (Sigma (fun _ : Finset α => ℕ)) :=
  (boundedSubsets ambient cut).sigma
    (fun flags => Finset.range (flags.card + 1))

theorem mem_records (ambient flags : Finset α) (cut e : ℕ) :
    (⟨flags, e⟩ : Sigma (fun _ : Finset α => ℕ)) ∈ records ambient cut ↔
      flags ⊆ ambient ∧ flags.card ≤ cut ∧ e ≤ flags.card := by
  simp [records, boundedSubsets_eq_filter, Finset.mem_powerset, Nat.lt_succ_iff, and_assoc]

theorem records_card (ambient : Finset α) (cut : ℕ) :
    (records ambient cut).card =
      ∑ flags ∈ ambient.powerset with flags.card ≤ cut, (flags.card + 1) := by
  simp only [records, boundedSubsets_eq_filter, Finset.card_sigma, Finset.card_range]

theorem records_card_layers (ambient : Finset α) (cut : ℕ) :
    (records ambient cut).card =
      ∑ j ∈ Finset.range (ambient.card + 1),
        if j ≤ cut then (j + 1) * ambient.card.choose j else 0 := by
  rw [records_card, Finset.sum_filter, Finset.sum_powerset]
  apply Finset.sum_congr rfl
  intro j hj
  have hconst :
      (∑ flags ∈ ambient.powersetCard j,
        if flags.card ≤ cut then flags.card + 1 else 0) =
      ∑ _flags ∈ ambient.powersetCard j, if j ≤ cut then j + 1 else 0 := by
    apply Finset.sum_congr rfl
    intro flags hf
    rw [(Finset.mem_powersetCard.mp hf).2]
  rw [hconst]
  by_cases hjc : j ≤ cut
  · simp [hjc, Nat.mul_comm]
  · simp [hjc]

private theorem choose_mono_below_half {n i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ n / 2) : n.choose i ≤ n.choose j := by
  induction j generalizing i with
  | zero =>
      have hi : i = 0 := by omega
      simp [hi]
  | succ j ih =>
      by_cases he : i = j + 1
      · simp [he]
      · have hij' : i ≤ j := by omega
        have hj' : j ≤ n / 2 := by omega
        exact (ih hij' hj').trans (Nat.choose_le_succ_of_lt_half_left (by omega))

/-- The complete box-family size is a polynomial factor times its final
binomial layer, as used in the written preprocessing bound. -/
theorem records_card_bound (ambient : Finset α) (cut : ℕ)
    (hcut : cut ≤ ambient.card / 2) :
    (records ambient cut).card ≤
      (ambient.card + 1) ^ 2 * ambient.card.choose cut := by
  rw [records_card_layers]
  calc
    _ ≤ ∑ _j ∈ Finset.range (ambient.card + 1),
          (ambient.card + 1) * ambient.card.choose cut := by
      apply Finset.sum_le_sum
      intro j hj
      by_cases hjc : j ≤ cut
      · simp only [hjc, ite_true]
        exact Nat.mul_le_mul
          (by have hh := Nat.div_le_self ambient.card 2; omega)
          (choose_mono_below_half hjc hcut)
      · simp only [hjc, ite_false]
        exact Nat.zero_le _
    _ = _ := by simp [pow_two, Nat.mul_assoc]

/-! ## The exact addition recurrence and query sum -/

instance (flags free leaf : Finset α) : Decidable (BoxMember flags free leaf) := by
  unfold BoxMember
  infer_instance

instance (q u leaf : Finset α) : Decidable (QueryBox q u leaf) := by
  unfold QueryBox
  infer_instance

/-- The signed sum stored in one box record. -/
def boxSum (flags free : Finset α) (weight : Finset α → ℤ) : ℤ :=
  ∑ leaf ∈ flags.powerset, if flags \ free ⊆ leaf then weight leaf else 0

theorem boxSum_extend (ambient flags free : Finset α) (weight : Finset α → ℤ)
    (hf : flags ⊆ ambient) :
    boxSum flags free weight =
      ∑ leaf ∈ ambient.powerset,
        if BoxMember flags free leaf then weight leaf else 0 := by
  unfold boxSum
  calc
    _ = ∑ leaf ∈ flags.powerset,
          if BoxMember flags free leaf then weight leaf else 0 := by
      apply Finset.sum_congr rfl
      intro leaf hl
      simp only [BoxMember, Finset.mem_powerset.mp hl, true_and]
    _ = _ := by
      apply Finset.sum_subset
      · intro leaf hl
        exact Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hl).trans hf)
      · intro leaf hl hnl
        have hn : ¬ BoxMember flags free leaf := by
          intro h
          exact hnl (Finset.mem_powerset.mpr h.1)
        simp only [hn, ite_false]

/-- A record with no free positions is the original leaf value. -/
theorem boxSum_empty (flags : Finset α) (weight : Finset α → ℤ) :
    boxSum flags ∅ weight = weight flags := by
  unfold boxSum
  simp only [Finset.sdiff_empty]
  rw [Finset.sum_eq_single flags]
  · simp
  · intro leaf hl hne
    have hn : ¬ flags ⊆ leaf := by
      intro hfl
      apply hne
      ext x
      exact ⟨fun hx => (Finset.mem_powerset.mp hl) hx, fun hx => hfl hx⟩
    simp only [hn, ite_false]
  · intro h
    exact False.elim (h (Finset.mem_powerset.mpr (Finset.Subset.refl flags)))

/-- Resolving one free flag is exactly one addition of an included child and an
excluded child. The theorem applies to arbitrary signed leaf values. -/
theorem boxSum_resolve (flags free : Finset α) (weight : Finset α → ℤ)
    (a : α) (hfree : free ⊆ flags) (ha : a ∈ free) :
    boxSum flags free weight =
      boxSum flags (free.erase a) weight +
      boxSum (flags.erase a) (free.erase a) weight := by
  have haf : a ∈ flags := hfree ha
  have hdinc : flags \ free.erase a = insert a (flags \ free) := by
    ext x
    by_cases hxa : x = a
    · subst x
      simp [haf]
    · simp [hxa]
  have hdexc : flags.erase a \ free.erase a = flags \ free := by
    ext x
    by_cases hxa : x = a
    · subst x
      simp [ha]
    · simp [hxa]
  have hinc : boxSum flags (free.erase a) weight =
      ∑ leaf ∈ flags.powerset,
        if flags \ free ⊆ leaf ∧ a ∈ leaf then weight leaf else 0 := by
    unfold boxSum
    rw [hdinc]
    apply Finset.sum_congr rfl
    intro leaf hl
    simp only [Finset.insert_subset_iff, and_comm]
  have hexc : boxSum (flags.erase a) (free.erase a) weight =
      ∑ leaf ∈ flags.powerset,
        if flags \ free ⊆ leaf ∧ a ∉ leaf then weight leaf else 0 := by
    unfold boxSum
    rw [hdexc]
    calc
      _ = ∑ leaf ∈ (flags.erase a).powerset,
            if flags \ free ⊆ leaf ∧ a ∉ leaf then weight leaf else 0 := by
        apply Finset.sum_congr rfl
        intro leaf hl
        have han : a ∉ leaf := by
          intro hal
          exact Finset.notMem_erase a flags ((Finset.mem_powerset.mp hl) hal)
        simp only [han, not_false_eq_true, and_true]
      _ = _ := by
        apply Finset.sum_subset
        · intro leaf hl
          exact Finset.mem_powerset.mpr
            ((Finset.mem_powerset.mp hl).trans (Finset.erase_subset a flags))
        · intro leaf hl hnl
          have hal : a ∈ leaf := by
            by_contra han
            apply hnl
            apply Finset.mem_powerset.mpr
            intro x hx
            refine Finset.mem_erase.mpr ⟨?_, (Finset.mem_powerset.mp hl) hx⟩
            intro he
            subst x
            exact han hx
          simp only [hal, not_true_eq_false, and_false, ite_false]
  rw [hinc, hexc, ← Finset.sum_add_distrib]
  unfold boxSum
  apply Finset.sum_congr rfl
  intro leaf hl
  by_cases hr : flags \ free ⊆ leaf <;> by_cases hal : a ∈ leaf <;> simp [hr, hal]

theorem resolved_children_in_records (ambient flags free : Finset α) (cut : ℕ)
    (hfa : flags ⊆ ambient) (hcut : flags.card ≤ cut)
    (hinit : IsInitial flags free) (hn : free.Nonempty) :
    let a := free.max' hn
    (⟨flags, (free.erase a).card⟩ : Sigma (fun _ : Finset α => ℕ)) ∈ records ambient cut ∧
    (⟨flags.erase a, (free.erase a).card⟩ : Sigma (fun _ : Finset α => ℕ)) ∈
      records ambient cut ∧
    (free.erase a).card < free.card := by
  dsimp
  have hi := hinit.erase_max_included hn
  have he := hinit.erase_max_excluded hn
  refine ⟨(mem_records ambient flags cut _).mpr ⟨hfa, hcut, Finset.card_le_card hi.1⟩,
    (mem_records ambient (flags.erase _) cut _).mpr
      ⟨(Finset.erase_subset _ flags).trans hfa,
        (Finset.card_le_card (Finset.erase_subset _ flags)).trans hcut,
        Finset.card_le_card he.1⟩, ?_⟩
  rw [Finset.card_erase_of_mem (Finset.max'_mem free hn)]
  have hp := Finset.card_pos.mpr hn
  omega

/-- Every box generated by a query belongs to the preprocessed canonical family
at cutoff `q.card-t`. Its free coordinates are reconstructed from their size. -/
theorem query_record (ambient q u : Finset α) (t : ℕ)
    (hqa : q ⊆ ambient) (hu : u ∈ q.powersetCard t) :
    (⟨q \ u, (queryFree q u).card⟩ : Sigma (fun _ : Finset α => ℕ)) ∈
      records ambient (q.card - t) ∧
    queryFree q u = smallest (queryFree q u).card (q \ u) := by
  obtain ⟨huq, huc⟩ := Finset.mem_powersetCard.mp hu
  have hi := queryFree_initial q u
  refine ⟨(mem_records ambient (q \ u) (q.card - t) _).mpr
    ⟨Finset.sdiff_subset.trans hqa, ?_, Finset.card_le_card hi.1⟩, hi.eq_smallest⟩
  rw [Finset.card_sdiff_of_subset huq, huc]

private theorem query_fiber_sum (q leaf : Finset α) (t : ℕ)
    (weight : Finset α → ℤ) (hl : leaf ∈ q.powerset) :
    (∑ u ∈ q.powersetCard t, if QueryBox q u leaf then weight leaf else 0) =
      if (q \ leaf).card < t then 0 else weight leaf := by
  by_cases hs : (q \ leaf).card < t
  · simp only [hs, ite_true]
    apply Finset.sum_eq_zero
    intro u hu
    simp only [no_queryBox_of_few_missing q leaf u t hu hs, ite_false]
  · have ht : t ≤ (q \ leaf).card := by omega
    obtain ⟨u, hu, huniq⟩ := queryBox_partition q leaf t (Finset.mem_powerset.mp hl) ht
    rw [Finset.sum_eq_single u]
    · simp [hu.2, hs]
    · intro v hv hvn
      have hn : ¬ QueryBox q v leaf := by
        intro hb
        exact hvn (huniq v ⟨hv, hb⟩)
      simp only [hn, ite_false]
    · intro h
      exact False.elim (h hu.1)

/-- The full query partition as an exact signed-sum identity: explicit leaves
with fewer than `t` missing positions, plus one lookup per `t`-subset. -/
theorem sparse_query_identity (q : Finset α) (t : ℕ) (weight : Finset α → ℤ) :
    (∑ leaf ∈ q.powerset, weight leaf) =
      (∑ leaf ∈ q.powerset with (q \ leaf).card < t, weight leaf) +
      ∑ u ∈ q.powersetCard t, boxSum (q \ u) (queryFree q u) weight := by
  have hboxes :
      (∑ u ∈ q.powersetCard t, boxSum (q \ u) (queryFree q u) weight) =
      ∑ leaf ∈ q.powerset, if (q \ leaf).card < t then 0 else weight leaf := by
    calc
      _ = ∑ u ∈ q.powersetCard t, ∑ leaf ∈ q.powerset,
            if QueryBox q u leaf then weight leaf else 0 := by
        apply Finset.sum_congr rfl
        intro u hu
        exact boxSum_extend q (q \ u) (queryFree q u) weight Finset.sdiff_subset
      _ = ∑ leaf ∈ q.powerset, ∑ u ∈ q.powersetCard t,
            if QueryBox q u leaf then weight leaf else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro leaf hl
        exact query_fiber_sum q leaf t weight hl
  rw [hboxes, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro leaf hl
  by_cases h : (q \ leaf).card < t <;> simp [h]

/-! ## Number of query accesses -/

def explicitLeaves (q : Finset α) (t : ℕ) : Finset (Finset α) :=
  ((Finset.range t).biUnion (fun j => q.powersetCard j)).image (fun missing => q \ missing)

theorem mem_explicitLeaves (q leaf : Finset α) (t : ℕ) :
    leaf ∈ explicitLeaves q t ↔ leaf ⊆ q ∧ (q \ leaf).card < t := by
  constructor
  · intro hl
    obtain ⟨missing, hm, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨j, hj, hmj⟩ := Finset.mem_biUnion.mp hm
    obtain ⟨hmq, hmc⟩ := Finset.mem_powersetCard.mp hmj
    refine ⟨Finset.sdiff_subset, ?_⟩
    rw [Finset.sdiff_sdiff_eq_self hmq, hmc]
    exact Finset.mem_range.mp hj
  · rintro ⟨hlq, hsmall⟩
    apply Finset.mem_image.mpr
    refine ⟨q \ leaf, ?_, Finset.sdiff_sdiff_eq_self hlq⟩
    exact Finset.mem_biUnion.mpr
      ⟨(q \ leaf).card, Finset.mem_range.mpr hsmall,
        Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, rfl⟩⟩

theorem explicitLeaves_eq_filter (q : Finset α) (t : ℕ) :
    explicitLeaves q t = q.powerset.filter (fun leaf => (q \ leaf).card < t) := by
  ext leaf
  simp only [mem_explicitLeaves, Finset.mem_filter, Finset.mem_powerset]

private theorem explicitLeaves_card_le_records (q : Finset α) (t : ℕ) :
    (explicitLeaves q t).card ≤ (records q t).card := by
  apply Finset.card_le_card_of_injOn
    (fun leaf => (⟨q \ leaf, 0⟩ : Sigma (fun _ : Finset α => ℕ)))
  · intro leaf hl
    obtain ⟨hlq, hsmall⟩ := (mem_explicitLeaves q leaf t).mp hl
    exact (mem_records q (q \ leaf) t 0).mpr
      ⟨Finset.sdiff_subset, Nat.le_of_lt hsmall, Nat.zero_le _⟩
  · intro a ha b hb he
    have hqa := ((mem_explicitLeaves q a t).mp ha).1
    have hqb := ((mem_explicitLeaves q b t).mp hb).1
    have hc : q \ a = q \ b := congrArg (fun r : Sigma (fun _ : Finset α => ℕ) => r.1) he
    calc
      a = q \ (q \ a) := (Finset.sdiff_sdiff_eq_self hqa).symm
      _ = q \ (q \ b) := congrArg (fun s => q \ s) hc
      _ = b := Finset.sdiff_sdiff_eq_self hqb

/-- The exact query identity uses at most a polynomial factor times `choose(mu,t)`
leaf evaluations and box lookups. The work-item domains above enumerate just
the required cardinality layers. -/
theorem sparse_query_access_bound (q : Finset α) (t : ℕ) (ht : t ≤ q.card / 2) :
    (explicitLeaves q t).card + (q.powersetCard t).card ≤
      ((q.card + 1) ^ 2 + 1) * q.card.choose t := by
  have hsmall := (explicitLeaves_card_le_records q t).trans (records_card_bound q t ht)
  rw [Finset.card_powersetCard]
  calc
    _ ≤ (q.card + 1) ^ 2 * q.card.choose t + q.card.choose t :=
      Nat.add_le_add_right hsmall _
    _ = _ := by rw [Nat.add_mul, one_mul]

/-- Query identity using the cardinality-layer enumeration of explicit leaves. -/
theorem sparse_query_identity_enumerated (q : Finset α) (t : ℕ)
    (weight : Finset α → ℤ) :
    (∑ leaf ∈ q.powerset, weight leaf) =
      (∑ leaf ∈ explicitLeaves q t, weight leaf) +
      ∑ u ∈ q.powersetCard t, boxSum (q \ u) (queryFree q u) weight := by
  simpa only [explicitLeaves_eq_filter] using sparse_query_identity q t weight

end ThreeSum.SparseBoxes
end

section
/-! unit: Submission.ThreeSum.ExplicitLayers (from Submission/Submission/ThreeSum/ExplicitLayers.lean) -/

/-! # Exact values and sizes of the explicitly evaluated missing layers -/

namespace ThreeSum.ExplicitLayers

open Finset ThreeSum.SubsetAddress
open scoped BigOperators

@[simp] theorem missing_length {W : ℕ} (Q : Finset (Fin W)) (t : ℕ) :
    (SignedLeaf.explicitMissing Q t).length = layerOffset Q.card t := by
  unfold SignedLeaf.explicitMissing
  rw [List.length_flatMap]
  simp only [QueryCoordinates.missingSets_length]
  have he := List.sum_toFinset (fun j => Q.card.choose j) (List.nodup_range (n := t))
  simpa only [List.toFinset_range,layerOffset] using he.symm

@[simp] theorem leaves_length {W : ℕ} (Q : Finset (Fin W)) (t : ℕ) :
    (SignedLeaf.explicitLeaves Q t).length = layerOffset Q.card t := by
  simp [SignedLeaf.explicitLeaves]

theorem choose_le_offset {c j t : ℕ} (hj : j < t) : c.choose j ≤ layerOffset c t := by
  exact Finset.single_le_sum (fun i hi => Nat.zero_le (c.choose i)) (Finset.mem_range.mpr hj)

def valueSum {W : ℕ} (Q : Finset (Fin W)) (weight : Finset (Fin W) → ℤ) (t : ℕ) : ℤ :=
  ((SignedLeaf.explicitLeaves Q t).map weight).sum

@[simp] theorem valueSum_zero {W : ℕ} (Q : Finset (Fin W)) (weight : Finset (Fin W) → ℤ) :
    valueSum Q weight 0 = 0 := by
  simp [valueSum,SignedLeaf.explicitLeaves,SignedLeaf.explicitMissing]

theorem valueSum_succ {W : ℕ} (Q : Finset (Fin W)) (weight : Finset (Fin W) → ℤ) (t : ℕ) :
    valueSum Q weight (t+1) = valueSum Q weight t+
      ((QueryCoordinates.missingSets Q t).map fun U => weight (Q \ U)).sum := by
  simp [valueSum,SignedLeaf.explicitLeaves,SignedLeaf.explicitMissing,List.range_succ,
    List.flatMap_append,List.map_append,List.map_map,Function.comp_def,List.sum_append]

theorem valueSum_abs_le {W B : ℕ} (Q : Finset (Fin W)) (weight : Finset (Fin W) → ℤ) (t : ℕ)
    (hw : ∀ S, S ⊆ Q → |weight S| ≤ B) :
    |valueSum Q weight t| ≤ ((layerOffset Q.card t*B : ℕ) : ℤ) := by
  have hh := List.abs_sum_take_map_le (SignedLeaf.explicitLeaves Q t) weight
    (fun S hs => hw S ((SignedLeaf.mem_explicitLeaves Q S t).mp hs).1)
    (SignedLeaf.explicitLeaves Q t).length
  have he : (SignedLeaf.explicitLeaves Q t).length =
      ((SignedLeaf.explicitLeaves Q t).map weight).length := (List.length_map _).symm
  rw [he,List.take_length] at hh
  simpa only [valueSum,List.length_map,leaves_length,Nat.cast_mul] using hh

theorem valueSum_eq_explicit {W : ℕ} (Q : Finset (Fin W)) (weight : Finset (Fin W) → ℤ) (t : ℕ) :
    valueSum Q weight t = ∑ S ∈ SparseBoxes.explicitLeaves Q t, weight S := by
  have he : (SignedLeaf.explicitLeaves Q t).toFinset = SparseBoxes.explicitLeaves Q t := by
    ext S
    simp only [List.mem_toFinset,SignedLeaf.mem_explicitLeaves,SparseBoxes.mem_explicitLeaves]
  rw [valueSum,← List.sum_toFinset weight (SignedLeaf.explicitLeaves_nodup Q t),he]

theorem sparse_identity {W : ℕ} (Q : Finset (Fin W)) (weight : Finset (Fin W) → ℤ) (t : ℕ) :
    (∑ S ∈ Q.powerset, weight S) = valueSum Q weight t+
      ∑ U ∈ Q.powersetCard t, SparseBoxes.boxSum (Q \ U) (SparseBoxes.queryFree Q U) weight := by
  rw [valueSum_eq_explicit]
  exact SparseBoxes.sparse_query_identity_enumerated Q t weight

end ThreeSum.ExplicitLayers
end

section
/-! unit: Submission.ThreeSum.BoxStages (from Submission/Submission/ThreeSum/BoxStages.lean) -/

/-!
# Canonical sparse boxes as stored prefix-zeta stages

A global coordinate prefix intersects each flagged set in an initial
segment. Storing those initialCoords stages uses only a polynomial factor more
than the compact downset. The resulting entries are exactly the signed
box sums used by the sparse-query partition.
-/

namespace ThreeSum.BoxStages

open Finset

def initialCoords (L j : ℕ) : Finset (Fin L) := univ.filter fun a => a.val < j

@[simp] theorem mem_prefix {L j : ℕ} (a : Fin L) : a ∈ initialCoords L j ↔ a.val < j := by
  simp [initialCoords]

@[simp] theorem prefix_zero (L : ℕ) : initialCoords L 0 = ∅ := by
  ext a
  simp

@[simp] theorem prefix_all (L : ℕ) : initialCoords L L = univ := by
  ext a
  simp only [mem_prefix,mem_univ,iff_true]
  exact a.isLt

def nextCoord {L : ℕ} (j : ℕ) (hj : j < L) : Fin L := ⟨j,hj⟩

theorem nextCoord_not_mem {L j : ℕ} (hj : j < L) : nextCoord j hj ∉ initialCoords L j := by
  simp [nextCoord]

theorem prefix_succ {L j : ℕ} (hj : j < L) :
    initialCoords L (j+1) = insert (nextCoord j hj) (initialCoords L j) := by
  ext a
  simp only [mem_prefix,Finset.mem_insert,Fin.ext_iff,nextCoord]
  omega

def stageValue {L : ℕ} (f : Finset (Fin L) → ℤ) (j : ℕ) : Finset (Fin L) → ℤ :=
  Subset.partialZeta (initialCoords L j) f

@[simp] theorem stageValue_zero {L : ℕ} (f : Finset (Fin L) → ℤ) : stageValue f 0 = f := by
  funext S
  simp [stageValue,Subset.partialZeta_empty]

theorem stageValue_succ {L j : ℕ} (f : Finset (Fin L) → ℤ) (hj : j < L) :
    stageValue f (j+1) = Subset.zetaStep (nextCoord j hj) (stageValue f j) := by
  funext S
  rw [stageValue,prefix_succ hj]
  exact Subset.partialZeta_insert f S (initialCoords L j) (nextCoord j hj) (nextCoord_not_mem hj)

@[simp] theorem stageValue_all {L : ℕ} (f : Finset (Fin L) → ℤ) :
    stageValue f L = Subset.zeta f := by
  funext S
  have he : S \ univ = (∅ : Finset (Fin L)) := by ext a; simp
  simp [stageValue,Subset.partialZeta,Subset.zeta,he]

theorem stageValue_abs_le {L cut U : ℕ} (f : Finset (Fin L) → ℤ)
    (hf : ∀ S, S.card ≤ cut → |f S| ≤ U) :
    ∀ j ≤ L, ∀ S, S.card ≤ cut → |stageValue f j S| ≤ ((2^j*U : ℕ) : ℤ) := by
  intro j
  induction j with
  | zero =>
    intro hj S hS
    simpa only [stageValue_zero,pow_zero,one_mul] using hf S hS
  | succ j ih =>
    intro hj S hS
    have hjL : j < L := by omega
    have h₁ := ih (by omega) S hS
    have h₂ := ih (by omega) (S.erase (nextCoord j hjL))
      (Subset.zetaStep_stays_in_downset S (nextCoord j hjL) cut hS)
    have hdouble : ((2^(j+1)*U : ℕ) : ℤ) =
        ((2^j*U : ℕ) : ℤ)+((2^j*U : ℕ) : ℤ) := by
      push_cast
      rw [pow_succ]
      ring
    rw [stageValue_succ f hjL,Subset.zetaStep,hdouble]
    split
    · exact (abs_add_le _ _).trans (add_le_add h₁ h₂)
    · exact h₁.trans (by have hn : (0 : ℤ) ≤ ((2^j*U : ℕ) : ℤ) := Int.natCast_nonneg _; omega)

theorem partialZeta_eq_boxSum {L : ℕ} (weight : Finset (Fin L) → ℤ)
    (flags processed : Finset (Fin L)) :
    Subset.partialZeta processed weight flags =
      SparseBoxes.boxSum flags (flags ∩ processed) weight := by
  have hrequired : flags \ (flags ∩ processed) = flags \ processed := by
    ext a
    simp only [mem_sdiff,mem_inter]
    tauto
  unfold Subset.partialZeta SparseBoxes.boxSum
  rw [hrequired,← Finset.sum_filter]
  apply Finset.sum_bij (fun x _ => (flags \ processed) ∪ x)
  · intro x hx
    have hsub := Finset.mem_powerset.mp hx
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr ?_,Finset.subset_union_left⟩
    exact Finset.union_subset Finset.sdiff_subset (hsub.trans Finset.inter_subset_left)
  · intro x hx y hy he
    have hxp := (Finset.mem_powerset.mp hx).trans Finset.inter_subset_right
    have hyp := (Finset.mem_powerset.mp hy).trans Finset.inter_subset_right
    ext a
    constructor
    · intro ha
      have he' : a ∈ (flags \ processed) ∪ y := he ▸ Finset.mem_union_right _ ha
      rcases Finset.mem_union.mp he' with hh | hh
      · exact False.elim ((Finset.mem_sdiff.mp hh).2 (hxp ha))
      · exact hh
    · intro ha
      have he' : a ∈ (flags \ processed) ∪ x := he.symm ▸ Finset.mem_union_right _ ha
      rcases Finset.mem_union.mp he' with hh | hh
      · exact False.elim ((Finset.mem_sdiff.mp hh).2 (hyp ha))
      · exact hh
  · intro leaf hl
    obtain ⟨hleaf,hrequired⟩ := Finset.mem_filter.mp hl
    have hlf := Finset.mem_powerset.mp hleaf
    refine ⟨leaf ∩ processed,Finset.mem_powerset.mpr ?_,?_⟩
    · intro a ha
      exact Finset.mem_inter.mpr ⟨hlf (Finset.mem_inter.mp ha).1,(Finset.mem_inter.mp ha).2⟩
    · ext a
      simp only [mem_union,mem_sdiff,mem_inter]
      constructor
      · rintro (⟨haf,hap⟩ | ⟨hal,hap⟩)
        · exact hrequired (Finset.mem_sdiff.mpr ⟨haf,hap⟩)
        · exact hal
      · intro hal
        by_cases hap : a ∈ processed
        · exact Or.inr ⟨hal,hap⟩
        · exact Or.inl ⟨hlf hal,hap⟩
  · intro x hx
    rfl

theorem stageValue_eq_boxSum {L : ℕ} (weight : Finset (Fin L) → ℤ)
    (j : ℕ) (flags : Finset (Fin L)) :
    stageValue weight j flags = SparseBoxes.boxSum flags (flags ∩ initialCoords L j) weight :=
  partialZeta_eq_boxSum weight flags (initialCoords L j)

theorem queryFree_prefix {L : ℕ} (q u : Finset (Fin L)) (hu : u.Nonempty) :
    SparseBoxes.queryFree q u = (q \ u) ∩ initialCoords L (u.min' hu).val := by
  rw [SparseBoxes.queryFree_eq_filter_min q u hu]
  ext a
  simp only [mem_filter,mem_inter,mem_prefix]
  rfl

theorem query_box_stage {L : ℕ} (weight : Finset (Fin L) → ℤ)
    (q u : Finset (Fin L)) (hu : u.Nonempty) :
    SparseBoxes.boxSum (q \ u) (SparseBoxes.queryFree q u) weight =
      stageValue weight (u.min' hu).val (q \ u) := by
  rw [queryFree_prefix q u hu,stageValue_eq_boxSum]

end ThreeSum.BoxStages
end

section
/-! unit: Submission.ThreeSum.LightBoxStages (from Submission/Submission/ThreeSum/LightBoxStages.lean) -/

/-!
# Building and retaining every compact prefix-zeta stage

The fixed program computes the compact table stride, then makes one
coordinate pass per bit. All earlier stages remain available for canonical
sparse-box queries. Its workspace is `(L+2)*downsetCap + O(L^2)`, and its
time is a polynomial in `L` times `downsetCap`. Intermediate word bounds
are derived from the original table values.
-/

namespace ThreeSum.LightBoxStages

open Light ThreeSum.SubsetAddress ThreeSum.BoxStages ThreeSum.LightZetaCell
open ThreeSum.LightPascal ThreeSum.LightSubsetAddress

variable {lim : Limits} {P : Program}

def stageBase (base cap j : ℕ) : ℕ := base+j*cap

def StoredThrough {L : ℕ} (μ : ℕ → ℤ) (base cut : ℕ)
    (f : Finset (Fin L) → ℤ) (j : ℕ) : Prop :=
  ∀ i ≤ j, TableAt μ (stageBase base (downsetCap L cut) i) cut (stageValue f i)

def roundBody (pPass : ℕ) : Stmt :=
  .call pPass [v 0,v 1,v 6,
    (Expr.op Op.add (
    v 2 ) ( (Expr.op Op.mul (v 6 ) ( v 5)))),(Expr.op Op.add (v 2 ) ( (Expr.op Op.mul (((Expr.op Op.add (v 6 ) ( k 1))) ) ( v 5)))),v 3,v 4] 7

/-- Arguments: width, cutoff, base of all stage tables,
mask workspace, polynomial workspace. Stage zero initially holds `f`. -/
def body (pSize pPass : ℕ) : Stmt :=
  (Stmt.seq (
  .call pSize [v 0,v 1,v 4] 5 ) (
  .for 6 (v 0) (roundBody pPass)
))

def time (L cut : ℕ) : ℕ :=
  LightDownsetSize.time L+L*(LightZetaPass.time L cut+80)+80

def Inv {L : ℕ} (μ : ℕ → ℤ) (cut base maskBase work : ℕ)
    (f : Finset (Fin L) → ℤ) (j : ℕ) (σ : State) : Prop :=
  ∃ (r : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame [L,cut,base,maskBase,work,downsetCap L cut,j,r],μ'⟩ ∧
    StoredThrough μ' base cut f j ∧
    KeptBut μ μ' maskBase base ((L+1)*downsetCap L cut)

theorem meets
    {pMain pSize pPass pEnumSetup pEnum pBatch pCell pSetup pBuild pFill pRow pLinear pPowers pRank pOffset pErase : ℕ}
    (hmain : P[pMain]? = some (body pSize pPass))
    (hSize : P[pSize]? = some (LightDownsetSize.body pSetup pOffset))
    (hPass : P[pPass]? = some (LightZetaPass.body pEnumSetup pBatch))
    (hEnumSetup : P[pEnumSetup]? = some (LightSubsetEnumerationSetup.body pPowers pEnum))
    (hEnum : P[pEnum]? = some (LightSubsetEnumeration.body pEnum))
    (hBatch : P[pBatch]? = some (LightZetaBatch.body pCell))
    (hCell : P[pCell]? = some (LightZetaCell.body pSetup pOffset pErase pRank))
    (C : LightSubsetSetup.Procs P pSetup pBuild pFill pRow pLinear pPowers pRank)
    (hOffset : P[pOffset]? = some LightSubsetOffset.body)
    (hErase : P[pErase]? = some (LightMaskErase.body pErase))
    {μ : ℕ → ℤ} {L cut base maskBase work U d : ℕ}
    (f : Finset (Fin L) → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hcut : cut ≤ L)
    (hdata : base+(L+1)*downsetCap L cut ≤ maskBase)
    (hmasks : maskBase+downsetCap L cut ≤ work)
    (hspace : work+tableSize L+(L+1) ≤ lim.space)
    (hword : (((L+1)*2^(L+1) : ℕ) : ℤ) ≤ lim.word)
    (hvalueWord : ((2^L*U : ℕ) : ℤ) ≤ lim.word)
    (hread : TableAt μ base cut f) (hvalues : ∀ T, T.card ≤ cut → |f T| ≤ U)
    (hd : d+L+7 ≤ lim.depth) :
    Meets lim P pMain d [L,cut,base,maskBase,work] μ (time L cut)
      (fun _ μ' => StoredThrough μ' base cut f L ∧
        KeptBut μ μ' maskBase base ((L+1)*downsetCap L cut)) := by
  have hstage (i : ℕ) (hi : i ≤ L) :
      stageBase base (downsetCap L cut) i+downsetCap L cut ≤ maskBase := by
    have hm := Nat.mul_le_mul_right (downsetCap L cut) (Nat.succ_le_succ hi)
    unfold stageBase
    simp only [Nat.succ_mul,Nat.add_mul,Nat.one_mul] at hm hdata
    omega
  have hfirst := hstage 0 (by omega)
  simp only [stageBase,Nat.zero_mul,Nat.add_zero] at hfirst
  apply Meets.of_body hmain
  unfold body time
  have hs := LightDownsetSize.meets (d := d+1) (μ := μ)
    hSize C hOffset hw hspace hword hcut (by omega)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hs _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hs ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightDownsetSize.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightDownsetSize.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightDownsetSize.time] <;> omega)
      on_goal -1 => (rintro cap μ₁ ⟨hcap,hsizeKept⟩; try with_unfolding_none refine Ends.skip ?_))
  subst cap
  refine Ends.for (Inv μ cut base maskBase work f) L
    (LightZetaPass.time L cut+50) ?start ?round ?done ?bound
    (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightDownsetSize.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightDownsetSize.time] <;> first | omega | (ring_nf; omega))))
  case start =>
    refine ⟨0,μ₁,?_,?_,?_⟩
    · simp [update_frame_setLocal]
      change frame [(L : ℤ),cut,base,maskBase,work,downsetCap L cut,0] =
        frame ([(L : ℤ),cut,base,maskBase,work,downsetCap L cut,0] ++ [0])
      exact (frame_append_zeros _ 1).symm
    · intro i hi
      have he : i = 0 := by omega
      subst i
      intro S hS
      have hr := subsetRank_lt hS
      simpa only [stageBase,Nat.zero_mul,Nat.add_zero,stageValue_zero] using
        (hsizeKept _ (by omega)).trans (hread S hS)
    · intro i hi
      exact hsizeKept i (by omega)
  case round =>
    rintro j _ hj _ ⟨r,μ',rfl,hstored,hkept⟩
    have hsource := hstored j le_rfl
    have hsrc := hstage j (by omega)
    have hdst := hstage (j+1) (by omega)
    have hsep : Apart (stageBase base (downsetCap L cut) j) (downsetCap L cut)
        (stageBase base (downsetCap L cut) (j+1)) (downsetCap L cut) := by
      left
      simp [stageBase,Nat.add_mul,Nat.add_assoc]
    have hcurrentValues := stageValue_abs_le f hvalues j (Nat.le_of_lt hj)
    have hvalue : 2*(((2^j*U : ℕ) : ℤ)) ≤ lim.word := by
      have hp : (2^(j+1) : ℕ) ≤ 2^L := Nat.pow_le_pow_right (by decide) (by omega)
      have hu := Nat.mul_le_mul_right U hp
      have he : 2*(2^j*U) = 2^(j+1)*U := by rw [pow_succ]; ring
      have hh : (2*(2^j*U) : ℕ) ≤ 2^L*U := by rw [he]; exact hu
      exact (by exact_mod_cast hh : 2*(((2^j*U : ℕ) : ℤ)) ≤ ((2^L*U : ℕ) : ℤ)).trans hvalueWord
    have hc := LightZetaPass.meets (d := d+1) hPass hEnumSetup hEnum hBatch hCell
      C hOffset hErase (nextCoord j hj) (stageValue f j)
      hw hcut hsrc hdst hmasks hsep hspace hword hvalue hsource hcurrentValues (by omega)
    have hsrcCast : (base : ℤ)+(j : ℤ)*(downsetCap L cut : ℤ) =
        (stageBase base (downsetCap L cut) j : ℤ) := by
      simp [stageBase]
    have hdstCast : (base : ℤ)+((j : ℤ)+1)*(downsetCap L cut : ℤ) =
        (stageBase base (downsetCap L cut) (j+1) : ℤ) := by
      simp [stageBase]
    unfold roundBody
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hc ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, nextCoord, hsrcCast, hdstCast, ]; first | omega | (ring_nf; omega)) | omega | (simp [nextCoord, hsrcCast, hdstCast] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, nextCoord, hsrcCast, hdstCast] <;> omega)
      on_goal -1 => (rintro res μ₂ ⟨hnew,hpassKept⟩; try with_unfolding_none refine Ends.skip ?_))
    refine ⟨by simp,res,μ₂,?_,?_,?_⟩
    · simp [update_frame_setLocal]
    · intro i hi
      by_cases heq : i = j+1
      · subst i
        simpa only [stageValue_succ f hj] using hnew
      · have hij : i ≤ j := by omega
        have himul := Nat.mul_le_mul_right (downsetCap L cut) hij
        intro S hS
        have hr := subsetRank_lt hS
        have hbefore : stageBase base (downsetCap L cut) i+subsetRank S <
            stageBase base (downsetCap L cut) (j+1) := by
          unfold stageBase
          simp only [Nat.add_mul,Nat.one_mul]
          omega
        have hiend := hstage i (by omega)
        exact (hpassKept _ ⟨by omega,Or.inl hbefore⟩).trans (hstored i hij S hS)
    · intro i hi
      have hnextLow : base ≤ stageBase base (downsetCap L cut) (j+1) := by
        unfold stageBase
        omega
      have hnextHigh := hstage (j+1) (by omega)
      have hmul := Nat.mul_le_mul_right (downsetCap L cut) (show j+2 ≤ L+1 by omega)
      have hnextEnd : stageBase base (downsetCap L cut) (j+1)+downsetCap L cut ≤
          base+(L+1)*downsetCap L cut := by
        unfold stageBase
        simp only [Nat.add_mul,Nat.one_mul] at hmul ⊢
        omega
      exact (hpassKept i ⟨hi.1,by omega⟩).trans (hkept i hi)
  case done =>
    rintro _ _ ⟨r,μ',rfl,hstored,hkept⟩
    exact ⟨hstored,hkept⟩
  case bound =>
    rintro j _ hj _ ⟨r,μ',rfl,_,_⟩
    ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)

def program : Program :=
  [body 1 2,LightDownsetSize.body 6 13,LightZetaPass.body 3 4,
    LightSubsetEnumerationSetup.body 11 15,LightZetaBatch.body 5,
    LightZetaCell.body 6 13 14 12,LightSubsetSetup.body 7 11 12,
    buildBody 8 9,fillBody,rowBody 10,LightArray.linearBody,powTableBody,
    rankBody 12,LightSubsetOffset.body,LightMaskErase.body 14,LightSubsetEnumeration.body 15]

theorem program_procs : LightSubsetSetup.Procs program 6 7 8 9 10 11 12 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem program_meets {μ : ℕ → ℤ} {L cut base maskBase work U d : ℕ}
    (f : Finset (Fin L) → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hcut : cut ≤ L)
    (hdata : base+(L+1)*downsetCap L cut ≤ maskBase)
    (hmasks : maskBase+downsetCap L cut ≤ work)
    (hspace : work+tableSize L+(L+1) ≤ lim.space)
    (hword : (((L+1)*2^(L+1) : ℕ) : ℤ) ≤ lim.word)
    (hvalueWord : ((2^L*U : ℕ) : ℤ) ≤ lim.word)
    (hread : TableAt μ base cut f) (hvalues : ∀ T, T.card ≤ cut → |f T| ≤ U)
    (hd : d+L+7 ≤ lim.depth) :
    Meets lim program 0 d [L,cut,base,maskBase,work] μ (time L cut)
      (fun _ μ' => StoredThrough μ' base cut f L ∧
        KeptBut μ μ' maskBase base ((L+1)*downsetCap L cut)) :=
  meets rfl rfl rfl rfl rfl rfl rfl program_procs rfl rfl f hw hcut hdata hmasks
    hspace hword hvalueWord hread hvalues hd

theorem stored_zeta {μ : ℕ → ℤ} {L cut base : ℕ} {f : Finset (Fin L) → ℤ}
    (h : StoredThrough μ base cut f L) :
    TableAt μ (stageBase base (downsetCap L cut) L) cut (Subset.zeta f) := by
  simpa only [stageValue_all] using h L le_rfl

theorem stored_box_lookup {μ : ℕ → ℤ} {L cut base j : ℕ}
    {weight : Finset (Fin L) → ℤ} (h : StoredThrough μ base cut weight L) (hj : j ≤ L)
    (flags : Finset (Fin L)) (hflags : flags.card ≤ cut) :
    μ (stageBase base (downsetCap L cut) j+subsetRank flags) =
      SparseBoxes.boxSum flags (flags ∩ initialCoords L j) weight := by
  rw [h j hj flags hflags]
  exact stageValue_eq_boxSum weight j flags

theorem stored_query_box {μ : ℕ → ℤ} {L cut base : ℕ}
    {weight : Finset (Fin L) → ℤ} (h : StoredThrough μ base cut weight L)
    (q u : Finset (Fin L)) (hu : u.Nonempty) (hflags : (q \ u).card ≤ cut) :
    μ (stageBase base (downsetCap L cut) (u.min' hu).val+subsetRank (q \ u)) =
      SparseBoxes.boxSum (q \ u) (SparseBoxes.queryFree q u) weight := by
  rw [h (u.min' hu).val (Nat.le_of_lt (u.min' hu).isLt) (q \ u) hflags]
  exact (query_box_stage weight q u hu).symm

theorem time_bound {L cut : ℕ} (hcut : cut ≤ L) :
    time L cut ≤ 6000*(L+1)^4*(downsetCap L cut+1) := by
  have hc := LightZetaPass.time_bound hcut
  have hs := LightDownsetSize.time_bound L
  have hmul := Nat.mul_le_mul_left L hc
  have hpow₂ : (L+1)^2 ≤ (L+1)^4 := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow₄ : 1 ≤ (L+1)^4 := Nat.one_le_pow' 4 L
  have hlarge : (L+1)^4 ≤ (L+1)^4*(downsetCap L cut+1) := by
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hlin : L+1 ≤ (L+1)^4 := by
    have hh := Nat.pow_le_pow_right (show 1 ≤ L+1 by omega) (show 1 ≤ 4 by omega)
    simpa using hh
  have hlarge : (L+1)*((L+1)^3*(downsetCap L cut+1)) = (L+1)^4*(downsetCap L cut+1) := by ring
  have htrans : L*(4000*(L+1)^3*(downsetCap L cut+1)) ≤
      4000*((L+1)^4*(downsetCap L cut+1)) := by
    have hh := Nat.mul_le_mul_right (4000*(L+1)^3*(downsetCap L cut+1))
      (show L ≤ L+1 by omega)
    nlinarith [hlarge]
  unfold time
  nlinarith

end ThreeSum.LightBoxStages
end

section
/-! unit: Submission.ThreeSum.LightDownsetAddress (from Submission/Submission/ThreeSum/LightDownsetAddress.lean) -/

/-!
# A fixed program for the complete compact downset address

The input gives a mask and its known cardinality. The program constructs
its own Pascal and power tables, computes the layer rank, scans the layer
offset, and returns their sum. No table-correctness or algorithmic runtime
premise is supplied by the caller.
-/

namespace ThreeSum.LightDownsetAddress

open Light ThreeSum.SubsetAddress ThreeSum.LightPascal ThreeSum.LightSubsetAddress

variable {lim : Limits} {P : Program}

def body (pFresh pOffset : ℕ) : Stmt :=
  (Stmt.seq (
  .call pFresh [v 0,v 1,v 2,v 3] 4 ) (Stmt.seq (
  .call pOffset [v 3,v 0,v 1,v 0] 5 ) (
  .set 0 ((Expr.op Op.add (v 4 ) ( v 5)))
)))

def time (L : ℕ) : ℕ := LightSubsetSetup.time L + LightSubsetOffset.time L + 30

theorem meets {pMain pFresh pBuild pFill pRow pLinear pPowers pRank pOffset : ℕ}
    (hmain : P[pMain]? = some (body pFresh pOffset))
    (C : LightSubsetSetup.Procs P pFresh pBuild pFill pRow pLinear pPowers pRank)
    (hoff : P[pOffset]? = some LightSubsetOffset.body)
    {μ : ℕ → ℤ} {L k m work d : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hspace : work+tableSize L+(L+1) ≤ lim.space)
    (hword : (((L+1)*2^(L+1) : ℕ) : ℤ) ≤ lim.word)
    (hm : IsMask L k m) (hd : d+L+4 ≤ lim.depth) :
    Meets lim P pMain d [L,k,m,work] μ (time L)
      (fun r μ' => r = (downsetRank L m : ℤ) ∧ Kept μ μ' work) := by
  have hk := hm.le_width
  have hword₀ : ((2^(L+1) : ℕ) : ℤ) ≤ lim.word := by
    have hb : (2^(L+1) : ℕ) ≤ (L+1)*2^(L+1) := Nat.le_mul_of_pos_left _ (by omega)
    have hbZ : ((2^(L+1) : ℕ) : ℤ) ≤ (((L+1)*2^(L+1) : ℕ) : ℤ) := by
      exact_mod_cast hb
    exact hbZ.trans hword
  have hrank := (layerRank_lt hm).trans_le (Nat.choose_le_two_pow L k)
  have hoffset := LightSubsetOffset.layerOffset_bound L k
  have hscale := Nat.mul_le_mul_right (2^L) hk
  have hdouble := Nat.mul_le_mul_left (L+1)
    (show (2^L : ℕ) ≤ 2^(L+1) from Nat.pow_le_pow_right (by decide) (by omega))
  have hsumNat : layerRank L k m + layerOffset L k ≤ (L+1)*2^(L+1) := by
    nlinarith
  have hsum : (layerRank L k m : ℤ)+(layerOffset L k : ℤ) ≤ lim.word := by
    have hbZ : (layerRank L k m : ℤ)+(layerOffset L k : ℤ) ≤
        (((L+1)*2^(L+1) : ℕ) : ℤ) := by exact_mod_cast hsumNat
    exact hbZ.trans hword
  have hrNonneg : (0 : ℤ) ≤ (layerRank L k m : ℤ) := Int.natCast_nonneg _
  have hoNonneg : (0 : ℤ) ≤ (layerOffset L k : ℤ) := Int.natCast_nonneg _
  apply Meets.of_body hmain
  unfold body time
  have hsetup := LightSubsetSetup.meets (d := d+1) (μ := μ) C hw hspace hword₀ hm (by omega)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hsetup _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hsetup ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightSubsetSetup.time, LightSubsetOffset.time, buildTime, rowTime, LightArray.linearTime, powTableTime, rankTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightSubsetSetup.time, LightSubsetOffset.time, buildTime, rowTime, LightArray.linearTime, powTableTime, rankTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightSubsetSetup.time, LightSubsetOffset.time, buildTime, rowTime, LightArray.linearTime, powTableTime, rankTime] <;> omega)
      on_goal -1 => (rintro rank μ₁ ⟨hr,hT,hPow,hKept⟩; try with_unfolding_none refine Ends.skip ?_))
  have hscan := LightSubsetOffset.meets (d := d+1) hoff μ₁ hw (by omega) hword hT le_rfl hk
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hscan _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hscan ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightSubsetSetup.time, LightSubsetOffset.time, buildTime, rowTime, LightArray.linearTime, powTableTime, rankTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightSubsetSetup.time, LightSubsetOffset.time, buildTime, rowTime, LightArray.linearTime, powTableTime, rankTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightSubsetSetup.time, LightSubsetOffset.time, buildTime, rowTime, LightArray.linearTime, powTableTime, rankTime] <;> omega)
      on_goal -1 => (rintro offset μ₂ ⟨ho,hmem⟩; try with_unfolding_none refine Ends.skip ?_))
  subst μ₂
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen ((layerRank L k m + layerOffset L k : ℕ)) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hr, ho, LightSubsetSetup.time, LightSubsetOffset.time, buildTime, rowTime, LightArray.linearTime, powTableTime, rankTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [hr, ho, LightSubsetSetup.time, LightSubsetOffset.time, buildTime, rowTime, LightArray.linearTime, powTableTime, rankTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hr, ho, LightSubsetSetup.time, LightSubsetOffset.time, buildTime, rowTime, LightArray.linearTime, powTableTime, rankTime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine ⟨?_,hKept⟩
  simp [downsetRank,hm.2,Nat.add_comm]

def program : Program :=
  [body 1 8, LightSubsetSetup.body 2 6 7, buildBody 3 4, fillBody, rowBody 5,
    LightArray.linearBody, powTableBody, rankBody 7, LightSubsetOffset.body]

theorem program_procs : LightSubsetSetup.Procs program 1 2 3 4 5 6 7 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem program_meets {μ : ℕ → ℤ} {L k m work d : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hspace : work+tableSize L+(L+1) ≤ lim.space)
    (hword : (((L+1)*2^(L+1) : ℕ) : ℤ) ≤ lim.word)
    (hm : IsMask L k m) (hd : d+L+4 ≤ lim.depth) :
    Meets lim program 0 d [L,k,m,work] μ (time L)
      (fun r μ' => r = (downsetRank L m : ℤ) ∧ Kept μ μ' work) :=
  meets rfl program_procs rfl hw hspace hword hm hd

theorem time_bound (L : ℕ) : time L ≤ 1300*(L+1)^2 := by
  have h := LightSubsetSetup.time_bound L
  unfold time LightSubsetOffset.time
  nlinarith

end ThreeSum.LightDownsetAddress
end

section
/-! unit: Submission.ThreeSum.LightStageLookup (from Submission/Submission/ThreeSum/LightStageLookup.lean) -/

/-!
# Executing a stored partial-zeta or box lookup

This fixed program computes the compact downset stride and the queried
subset rank from freshly built tables. It then reads exactly one stored
stage cell. The specialized contracts connect that machine read to the
forced-prefix sum and to the canonical sparse-box sum.
-/

namespace ThreeSum.LightStageLookup

open Light ThreeSum.SubsetAddress ThreeSum.LightPascal ThreeSum.LightSubsetAddress

variable {lim : Limits} {P : Program}

def readAddr {L : ℕ} (cut base j : ℕ) (S : Finset (Fin L)) : ℕ :=
  base+j*downsetCap L cut+subsetRank S

/-- Arguments: width, cutoff, cardinality, mask, stage, table base,
polynomial scratch base. -/
def body (pSize pAddress : ℕ) : Stmt :=
  (Stmt.seq (
  .call pSize [v 0,v 1,v 6] 7 ) (Stmt.seq (
  .call pAddress [v 0,v 2,v 3,v 6] 8 ) (
  .set 0 (M ((Expr.op Op.add (Expr.op Op.add (v 5 ) ( (Expr.op Op.mul (v 4 ) ( v 7)) )) ( v 8))))
)))

def time (L : ℕ) : ℕ := LightDownsetSize.time L+LightDownsetAddress.time L+50

theorem meets {pMain pSize pAddress pSetup pBuild pFill pRow pLinear pPowers pRank pOffset : ℕ}
    (hmain : P[pMain]? = some (body pSize pAddress))
    (hSize : P[pSize]? = some (LightDownsetSize.body pSetup pOffset))
    (hAddress : P[pAddress]? = some (LightDownsetAddress.body pSetup pOffset))
    (C : LightSubsetSetup.Procs P pSetup pBuild pFill pRow pLinear pPowers pRank)
    (hOffset : P[pOffset]? = some LightSubsetOffset.body)
    {μ : ℕ → ℤ} {L cut base j work d : ℕ} (S : Finset (Fin L)) (value : ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hcut : cut ≤ L)
    (hdata : base+(L+1)*downsetCap L cut ≤ work)
    (hspace : work+tableSize L+(L+1) ≤ lim.space)
    (hword : (((L+1)*2^(L+1) : ℕ) : ℤ) ≤ lim.word)
    (hS : S.card ≤ cut) (hj : j ≤ L)
    (hread : μ (readAddr cut base j S) = value) (hd : d+L+5 ≤ lim.depth) :
    Meets lim P pMain d [L,cut,S.card,subsetMask S,j,base,work] μ (time L)
      (fun r μ' => r = value ∧ Kept μ μ' work) := by
  have hr := subsetRank_lt hS
  have hmul := Nat.mul_le_mul_right (downsetCap L cut) (Nat.succ_le_succ hj)
  have haddr : readAddr cut base j S < work := by
    unfold readAddr
    simp only [Nat.succ_mul,Nat.add_mul,Nat.one_mul] at hmul hdata
    omega
  have hindex : j*downsetCap L cut ≤ readAddr cut base j S := by unfold readAddr; omega
  apply Meets.of_body hmain
  unfold body time
  have hs := LightDownsetSize.meets (d := d+1) (μ := μ)
    hSize C hOffset hw hspace hword hcut (by omega)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hs _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hs ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightDownsetSize.time, LightDownsetAddress.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightDownsetSize.time, LightDownsetAddress.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightDownsetSize.time, LightDownsetAddress.time] <;> omega)
      on_goal -1 => (rintro cap μ₁ ⟨hcap,hkeep₁⟩; try with_unfolding_none refine Ends.skip ?_))
  have ha := LightDownsetAddress.meets (d := d+1) (μ := μ₁)
    hAddress C hOffset hw hspace hword (subsetMask_isMask S) (by omega)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (ha _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen ha ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightDownsetSize.time, LightDownsetAddress.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightDownsetSize.time, LightDownsetAddress.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightDownsetSize.time, LightDownsetAddress.time] <;> omega)
      on_goal -1 => (rintro rank μ₂ ⟨hrank,hkeep₂⟩; try with_unfolding_none refine Ends.skip ?_))
  have hrankS : rank = (subsetRank S : ℤ) := hrank
  have hread₂ : μ₂ (readAddr cut base j S) = value :=
    (hkeep₂ _ haddr).trans ((hkeep₁ _ haddr).trans hread)
  have haddrZ : ((base : ℤ)+(j : ℤ)*(downsetCap L cut : ℤ)+(subsetRank S : ℤ)).toNat =
      readAddr cut base j S := by
    have hh : (base : ℤ)+(j : ℤ)*(downsetCap L cut : ℤ)+(subsetRank S : ℤ) =
        (readAddr cut base j S : ℤ) := by simp [readAddr]
    rw [hh,Int.toNat_natCast]
  have hreadZ : μ₂ (((base : ℤ)+(j : ℤ)*(downsetCap L cut : ℤ)+(subsetRank S : ℤ)).toNat) = value := by
    rw [haddrZ,hread₂]
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen value ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hcap, hrankS, hreadZ, readAddr, LightDownsetSize.time, LightDownsetAddress.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hcap, hrankS, hreadZ, readAddr, LightDownsetSize.time, LightDownsetAddress.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hcap, hrankS, hreadZ, readAddr, LightDownsetSize.time, LightDownsetAddress.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  exact ⟨by simp,hkeep₁.trans hkeep₂⟩

def program : Program :=
  [body 1 2,LightDownsetSize.body 3 10,LightDownsetAddress.body 3 10,
    LightSubsetSetup.body 4 8 9,buildBody 5 6,fillBody,rowBody 7,
    LightArray.linearBody,powTableBody,rankBody 9,LightSubsetOffset.body]

theorem program_procs : LightSubsetSetup.Procs program 3 4 5 6 7 8 9 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem program_meets {μ : ℕ → ℤ} {L cut base j work d : ℕ}
    (S : Finset (Fin L)) (value : ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hcut : cut ≤ L)
    (hdata : base+(L+1)*downsetCap L cut ≤ work)
    (hspace : work+tableSize L+(L+1) ≤ lim.space)
    (hword : (((L+1)*2^(L+1) : ℕ) : ℤ) ≤ lim.word)
    (hS : S.card ≤ cut) (hj : j ≤ L)
    (hread : μ (readAddr cut base j S) = value) (hd : d+L+5 ≤ lim.depth) :
    Meets lim program 0 d [L,cut,S.card,subsetMask S,j,base,work] μ (time L)
      (fun r μ' => r = value ∧ Kept μ μ' work) :=
  meets rfl rfl rfl program_procs rfl S value hw hcut hdata hspace hword hS hj hread hd

theorem box_program_meets {μ : ℕ → ℤ} {L cut base j work d : ℕ}
    (flags : Finset (Fin L)) (weight : Finset (Fin L) → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hcut : cut ≤ L)
    (hdata : base+(L+1)*downsetCap L cut ≤ work)
    (hspace : work+tableSize L+(L+1) ≤ lim.space)
    (hword : (((L+1)*2^(L+1) : ℕ) : ℤ) ≤ lim.word)
    (hflags : flags.card ≤ cut) (hj : j ≤ L)
    (hstored : LightBoxStages.StoredThrough μ base cut weight L) (hd : d+L+5 ≤ lim.depth) :
    Meets lim program 0 d [L,cut,flags.card,subsetMask flags,j,base,work] μ (time L)
      (fun r μ' => r = SparseBoxes.boxSum flags (flags ∩ BoxStages.initialCoords L j) weight ∧
        Kept μ μ' work) := by
  apply program_meets flags _ hw hcut hdata hspace hword hflags hj ?_ hd
  simpa only [readAddr,LightBoxStages.stageBase] using
    LightBoxStages.stored_box_lookup hstored hj flags hflags

theorem forced_program_meets {μ : ℕ → ℤ} {L cut base j work d : ℕ}
    (pre tail : Finset (Fin L)) (f : Finset (Fin L) → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hcut : cut ≤ L)
    (hdata : base+(L+1)*downsetCap L cut ≤ work)
    (hspace : work+tableSize L+(L+1) ≤ lim.space)
    (hword : (((L+1)*2^(L+1) : ℕ) : ℤ) ≤ lim.word)
    (hcard : (pre ∪ tail).card ≤ cut) (hj : j ≤ L)
    (hp : Disjoint pre (SubsetStages.suffix L j)) (ht : tail ⊆ SubsetStages.suffix L j)
    (hstored : LightZetaStages.StoredThrough μ base cut f L) (hd : d+L+5 ≤ lim.depth) :
    Meets lim program 0 d [L,cut,(pre ∪ tail).card,subsetMask (pre ∪ tail),j,base,work] μ (time L)
      (fun r μ' => r = ∑ x ∈ tail.powerset, f (pre ∪ x) ∧ Kept μ μ' work) := by
  apply program_meets (pre ∪ tail) _ hw hcut hdata hspace hword hcard hj ?_ hd
  simpa only [readAddr,LightZetaStages.stageBase] using
    LightZetaStages.stored_forced_lookup hstored hj pre tail hp ht hcard

theorem time_bound (L : ℕ) : time L ≤ 2800*(L+1)^2 := by
  have hs := LightDownsetSize.time_bound L
  have ha := LightDownsetAddress.time_bound L
  have hp : 1 ≤ (L+1)^2 := Nat.one_le_pow' 2 L
  unfold time
  omega

end ThreeSum.LightStageLookup
end

section
/-! unit: Submission.ThreeSum.LightSign (from Submission/Submission/ThreeSum/LightSign.lean) -/

/-! # Exact alternating signs by a bounded coordinate-count loop -/

namespace ThreeSum.LightSign

open Light

variable {lim : Limits} {P : Program}

/-- Arguments: signed value and a nonnegative exponent. -/
def body : Stmt := .for 2 (v 1) (.set 0 ((Expr.op Op.sub (k 0 ) ( v 0))))

def time (e : ℕ) : ℕ := 20*e+20

def Inv (μ : ℕ → ℤ) (x : ℤ) (e j : ℕ) (σ : State) : Prop :=
  σ = ⟨frame [(-1 : ℤ)^j*x,e,j],μ⟩

theorem meets {pMain e d : ℕ} {x : ℤ} {μ : ℕ → ℤ}
    (hmain : P[pMain]? = some body)
    (hw : (lim.space : ℤ) ≤ lim.word) (he : e ≤ lim.space)
    (hvalue : |x| ≤ lim.word) :
    Meets lim P pMain d [x,e] μ (time e)
      (fun r μ' => r = (-1 : ℤ)^e*x ∧ μ' = μ) := by
  have hb (j : ℕ) : |(-1 : ℤ)^j*x| ≤ lim.word := by
    simpa only [abs_mul,abs_neg_one_pow,one_mul] using hvalue
  apply Meets.of_body hmain
  unfold body time
  refine Ends.for (Inv μ x e) e 10 ?start ?round ?done ?bound (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
  case start =>
    simp [Inv,update_frame_setLocal]
  case round =>
    rintro j _ hj _ rfl
    have hnext := abs_le.mp (hb (j+1))
    have htoggle : (0 : ℤ)-((-1 : ℤ)^j*x) = (-1 : ℤ)^(j+1)*x := by
      rw [pow_succ]
      ring
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen ((-1 : ℤ)^(j+1)*x) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, htoggle, ]; first | omega | (ring_nf; omega)) | omega | (simp [htoggle] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, htoggle] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    constructor
    · simp
    · simp [Inv,update_frame_setLocal]
  case done =>
    rintro _ _ rfl
    exact ⟨by simp,rfl⟩
  case bound =>
    rintro j _ hj _ rfl
    ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)

def program : Program := [body]

theorem program_meets {e d : ℕ} {x : ℤ} {μ : ℕ → ℤ}
    (hw : (lim.space : ℤ) ≤ lim.word) (he : e ≤ lim.space)
    (hvalue : |x| ≤ lim.word) :
    Meets lim program 0 d [x,e] μ (time e)
      (fun r μ' => r = (-1 : ℤ)^e*x ∧ μ' = μ) :=
  meets rfl hw he hvalue

end ThreeSum.LightSign
end

section
/-! unit: Submission.ThreeSum.LightSignedLeaf (from Submission/Submission/ThreeSum/LightSignedLeaf.lean) -/

/-!
# Evaluating one signed leaf by actual stored suffix-stage reads

The program forms the two disjoint prefix unions by integer addition,
computes both compact addresses, reads both stored transform cells, takes
their product, and applies the exact alternating sign. All arithmetic
bounds follow from the original histogram bounds.
-/

namespace ThreeSum.LightSignedLeaf

open Light ThreeSum.SubsetAddress ThreeSum.LightPascal ThreeSum.LightSubsetAddress

variable {lim : Limits} {P : Program}

/-- Width, source cutoff, suffix stage, left prefix cardinality and mask,
right prefix cardinality and mask, leaf cardinality and mask, two source
stage-array bases, polynomial scratch. -/
def body (pLookup pSign : ℕ) : Stmt :=
  (Stmt.seq (
  .call pLookup [v 0,v 1,(Expr.op Op.add (v 3 ) ( v 7)),(Expr.op Op.add (v 4 ) ( v 8)),v 2,v 9,v 11] 12 ) (Stmt.seq (
  .call pLookup [v 0,v 1,(Expr.op Op.add (v 5 ) ( v 7)),(Expr.op Op.add (v 6 ) ( v 8)),v 2,v 10,v 11] 13 ) (Stmt.seq (
  .set 14 ((Expr.op Op.mul (v 12 ) ( v 13))) ) (
  .call pSign [v 14,v 7] 0
))))

def time (W : ℕ) : ℕ := 2*LightStageLookup.time W+LightSign.time W+80

theorem meets {pMain pLookup pSign pSize pAddress pSetup pBuild pFill pRow pLinear pPowers pRank pOffset : ℕ}
    (hmain : P[pMain]? = some (body pLookup pSign))
    (hLookup : P[pLookup]? = some (LightStageLookup.body pSize pAddress))
    (hSign : P[pSign]? = some LightSign.body)
    (hSize : P[pSize]? = some (LightDownsetSize.body pSetup pOffset))
    (hAddress : P[pAddress]? = some (LightDownsetAddress.body pSetup pOffset))
    (C : LightSubsetSetup.Procs P pSetup pBuild pFill pRow pLinear pPowers pRank)
    (hOffset : P[pOffset]? = some LightSubsetOffset.body)
    {μ : ℕ → ℤ} {W cut stage baseL baseR work B D d : ℕ}
    (preL preR S : Finset (Fin W)) (f g : Finset (Fin W) → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hcut : cut ≤ W) (hstage : stage ≤ W)
    (hdataL : baseL+(W+1)*downsetCap W cut ≤ work)
    (hdataR : baseR+(W+1)*downsetCap W cut ≤ work)
    (hspace : work+tableSize W+(W+1) ≤ lim.space)
    (hword : (((W+1)*2^(W+1) : ℕ) : ℤ) ≤ lim.word)
    (hproductWord : (((2^stage*B)*(2^stage*D) : ℕ) : ℤ) ≤ lim.word)
    (hdisjL : Disjoint preL S) (hdisjR : Disjoint preR S)
    (hcardL : (preL ∪ S).card ≤ cut) (hcardR : (preR ∪ S).card ≤ cut)
    (hf : ∀ T, T.card ≤ cut → |f T| ≤ B)
    (hg : ∀ T, T.card ≤ cut → |g T| ≤ D)
    (hstoredL : LightZetaStages.StoredThrough μ baseL cut f W)
    (hstoredR : LightZetaStages.StoredThrough μ baseR cut g W)
    (hd : d+W+6 ≤ lim.depth) :
    Meets lim P pMain d
      [W,cut,stage,preL.card,subsetMask preL,preR.card,subsetMask preR,
        S.card,subsetMask S,baseL,baseR,work] μ (time W)
      (fun r μ' => r = SignedLeaf.value f g stage preL preR S ∧ Kept μ μ' work) := by
  have hScard : S.card ≤ W := by simpa using Finset.card_le_univ S
  have hCL : preL.card+S.card = (preL ∪ S).card := (Finset.card_union_of_disjoint hdisjL).symm
  have hCR : preR.card+S.card = (preR ∪ S).card := (Finset.card_union_of_disjoint hdisjR).symm
  have hML : subsetMask preL+subsetMask S = subsetMask (preL ∪ S) :=
    (SignedLeaf.subsetMask_disjoint_union preL S hdisjL).symm
  have hMR : subsetMask preR+subsetMask S = subsetMask (preR ∪ S) :=
    (SignedLeaf.subsetMask_disjoint_union preR S hdisjR).symm
  have hmaskWord (T : Finset (Fin W)) : (subsetMask T : ℤ) ≤ lim.word := by
    have hp : subsetMask T ≤ (W+1)*2^(W+1) :=
      (Nat.le_of_lt (subsetMask_isMask T).1).trans
        ((Nat.pow_le_pow_right (by decide) (by omega)).trans (Nat.le_mul_of_pos_left _ (by omega)))
    exact (by exact_mod_cast hp : (subsetMask T : ℤ) ≤ (((W+1)*2^(W+1) : ℕ) : ℤ)).trans hword
  have haddrR : LightStageLookup.readAddr cut baseR stage (preR ∪ S) < work := by
    have hr := subsetRank_lt hcardR
    have hm := Nat.mul_le_mul_right (downsetCap W cut) (Nat.succ_le_succ hstage)
    unfold LightStageLookup.readAddr
    simp only [Nat.succ_mul] at hm hdataR
    omega
  have hreadL : μ (LightStageLookup.readAddr cut baseL stage (preL ∪ S)) =
      SubsetStages.stageValue f stage (preL ∪ S) := by
    simpa only [LightStageLookup.readAddr,LightZetaStages.stageBase] using hstoredL stage hstage _ hcardL
  have hreadR : μ (LightStageLookup.readAddr cut baseR stage (preR ∪ S)) =
      SubsetStages.stageValue g stage (preR ∪ S) := by
    simpa only [LightStageLookup.readAddr,LightZetaStages.stageBase] using hstoredR stage hstage _ hcardR
  have hproduct : |SubsetStages.stageValue f stage (preL ∪ S)*
      SubsetStages.stageValue g stage (preR ∪ S)| ≤ lim.word := by
    rw [abs_mul]
    have h₁ := SubsetStages.stageValue_abs_le f hf stage hstage (preL ∪ S) hcardL
    have h₂ := SubsetStages.stageValue_abs_le g hg stage hstage (preR ∪ S) hcardR
    have hh := mul_le_mul h₁ h₂ (abs_nonneg _) (Int.natCast_nonneg _)
    exact hh.trans (by simpa only [Nat.cast_mul] using hproductWord)
  have hmaskLWord := hmaskWord (preL ∪ S)
  have hmaskRWord := hmaskWord (preR ∪ S)
  apply Meets.of_body hmain
  unfold body time
  have hcL := LightStageLookup.meets (d := d+1) (μ := μ)
    hLookup hSize hAddress C hOffset (preL ∪ S) _ hw hcut hdataL hspace hword hcardL hstage hreadL (by omega)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hcL _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hcL ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hCL, hML, LightStageLookup.time, LightSign.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hCL, hML, LightStageLookup.time, LightSign.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hCL, hML, LightStageLookup.time, LightSign.time] <;> omega)
      on_goal -1 => (rintro left μ₁ ⟨hleft,hkeepL⟩; try with_unfolding_none refine Ends.skip ?_))
  have hreadR₁ : μ₁ (LightStageLookup.readAddr cut baseR stage (preR ∪ S)) =
      SubsetStages.stageValue g stage (preR ∪ S) := (hkeepL _ haddrR).trans hreadR
  have hcR := LightStageLookup.meets (d := d+1) (μ := μ₁)
    hLookup hSize hAddress C hOffset (preR ∪ S) _ hw hcut hdataR hspace hword hcardR hstage hreadR₁ (by omega)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hcR _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hcR ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hCR, hMR, LightStageLookup.time, LightSign.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hCR, hMR, LightStageLookup.time, LightSign.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hCR, hMR, LightStageLookup.time, LightSign.time] <;> omega)
      on_goal -1 => (rintro right μ₂ ⟨hright,hkeepR⟩; try with_unfolding_none refine Ends.skip ?_))
  have hpBound := abs_le.mp hproduct
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (SubsetStages.stageValue f stage (preL ∪ S)*SubsetStages.stageValue g stage (preR ∪ S)) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hleft, hright, LightStageLookup.time, LightSign.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hleft, hright, LightStageLookup.time, LightSign.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hleft, hright, LightStageLookup.time, LightSign.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  have hsign := LightSign.meets (d := d+1) (μ := μ₂) (e := S.card) hSign hw (by omega) hproduct
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hsign _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hsign ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightStageLookup.time, LightSign.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightStageLookup.time, LightSign.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightStageLookup.time, LightSign.time] <;> omega)
      on_goal -1 => (rintro res μ₃ ⟨hres,hmem⟩; try with_unfolding_none refine Ends.skip ?_))
  subst μ₃
  exact ⟨hres,hkeepL.trans hkeepR⟩

def program : Program :=
  [body 1 12,LightStageLookup.body 2 3,LightDownsetSize.body 4 11,
    LightDownsetAddress.body 4 11,LightSubsetSetup.body 5 9 10,
    buildBody 6 7,fillBody,rowBody 8,LightArray.linearBody,powTableBody,
    rankBody 10,LightSubsetOffset.body,LightSign.body]

theorem program_procs : LightSubsetSetup.Procs program 4 5 6 7 8 9 10 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem program_meets {μ : ℕ → ℤ} {W cut stage baseL baseR work B D d : ℕ}
    (preL preR S : Finset (Fin W)) (f g : Finset (Fin W) → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hcut : cut ≤ W) (hstage : stage ≤ W)
    (hdataL : baseL+(W+1)*downsetCap W cut ≤ work)
    (hdataR : baseR+(W+1)*downsetCap W cut ≤ work)
    (hspace : work+tableSize W+(W+1) ≤ lim.space)
    (hword : (((W+1)*2^(W+1) : ℕ) : ℤ) ≤ lim.word)
    (hproductWord : (((2^stage*B)*(2^stage*D) : ℕ) : ℤ) ≤ lim.word)
    (hdisjL : Disjoint preL S) (hdisjR : Disjoint preR S)
    (hcardL : (preL ∪ S).card ≤ cut) (hcardR : (preR ∪ S).card ≤ cut)
    (hf : ∀ T, T.card ≤ cut → |f T| ≤ B)
    (hg : ∀ T, T.card ≤ cut → |g T| ≤ D)
    (hstoredL : LightZetaStages.StoredThrough μ baseL cut f W)
    (hstoredR : LightZetaStages.StoredThrough μ baseR cut g W)
    (hd : d+W+6 ≤ lim.depth) :
    Meets lim program 0 d
      [W,cut,stage,preL.card,subsetMask preL,preR.card,subsetMask preR,
        S.card,subsetMask S,baseL,baseR,work] μ (time W)
      (fun r μ' => r = SignedLeaf.value f g stage preL preR S ∧ Kept μ μ' work) :=
  meets rfl rfl rfl rfl rfl program_procs rfl preL preR S f g hw hcut hstage
    hdataL hdataR hspace hword hproductWord hdisjL hdisjR hcardL hcardR hf hg hstoredL hstoredR hd

theorem time_bound (W : ℕ) : time W ≤ 5800*(W+1)^2 := by
  have ht := LightStageLookup.time_bound W
  unfold time LightSign.time
  nlinarith

end ThreeSum.LightSignedLeaf
end

section
/-! unit: Submission.ThreeSum.LightLeafSum (from Submission/Submission/ThreeSum/LightLeafSum.lean) -/

/-!
# Summing a cardinality layer of explicit signed leaves

Missing masks are read from actual memory. Each complementary leaf is
formed by exact subtraction and evaluated from the two stored source
transforms. The source cutoff is independent of the smaller box cutoff.
-/

namespace ThreeSum.LightLeafSum

open Light ThreeSum.SubsetAddress ThreeSum.LightPascal ThreeSum.LightSubsetAddress

variable {lim : Limits} {P : Program}

def term {W : ℕ} (Q preL preR : Finset (Fin W)) (f g : Finset (Fin W) → ℤ)
    (stage : ℕ) (U : Finset (Fin W)) : ℤ := SignedLeaf.value f g stage preL preR (Q \ U)

def partialSum {W : ℕ} (Q preL preR : Finset (Fin W)) (f g : Finset (Fin W) → ℤ)
    (stage : ℕ) (missing : List (Finset (Fin W))) (j : ℕ) : ℤ :=
  ((missing.map (term Q preL preR f g stage)).take j).sum

theorem partialSum_succ {W : ℕ} (Q preL preR : Finset (Fin W)) (f g : Finset (Fin W) → ℤ)
    (stage : ℕ) (missing : List (Finset (Fin W))) {j : ℕ} (hj : j < missing.length) :
    partialSum Q preL preR f g stage missing (j+1) =
      partialSum Q preL preR f g stage missing j+term Q preL preR f g stage missing[j] := by
  unfold partialSum
  rw [List.sum_take_succ _ _ (by simpa using hj),List.getElem_map]

@[simp] theorem partialSum_length {W : ℕ} (Q preL preR : Finset (Fin W))
    (f g : Finset (Fin W) → ℤ) (stage : ℕ) (missing : List (Finset (Fin W))) :
    partialSum Q preL preR f g stage missing missing.length =
      (missing.map (term Q preL preR f g stage)).sum := by
  unfold partialSum
  have he : missing.length = (missing.map (term Q preL preR f g stage)).length :=
    (List.length_map _).symm
  rw [he,List.take_length]

def roundBody (pLeaf : ℕ) : Stmt :=
  (Stmt.seq (
  .call pLeaf [v 0,v 1,v 2,v 3,v 4,v 5,v 6,(Expr.op Op.sub (v 7 ) ( v 9)),
    (Expr.op Op.sub (
    v 8 ) ( M ((Expr.op Op.add (v 11 ) ( v 16))))),v 12,v 13,v 14] 17 ) (
  .set 15 ((Expr.op Op.add (v 15 ) ( v 17)))
))

/-- Width, source cutoff, suffix stage, two prefixes (cardinality and mask),
query cardinality and mask, missing cardinality, mask count, mask buffer,
two source-stage bases and scratch. -/
def body (pLeaf : ℕ) : Stmt :=
  (Stmt.seq (
  .set 15 (k 0) ) (Stmt.seq (
  .for 16 (v 10) (roundBody pLeaf) ) (
  .set 0 (v 15)
)))

def time (W n : ℕ) : ℕ := n*(LightSignedLeaf.time W+60)+40

def Inv {W : ℕ} (μ : ℕ → ℤ) (Q preL preR : Finset (Fin W))
    (f g : Finset (Fin W) → ℤ) (stage : ℕ) (missing : List (Finset (Fin W)))
    (cut t maskBase baseL baseR work j : ℕ) (σ : State) : Prop :=
  ∃ (r : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame [W,cut,stage,preL.card,subsetMask preL,preR.card,subsetMask preR,
      Q.card,subsetMask Q,t,missing.length,maskBase,baseL,baseR,work,
      partialSum Q preL preR f g stage missing j,j,r],μ'⟩ ∧ Kept μ μ' work

theorem meets {pMain pLeaf pLookup pSign pSize pAddress pSetup pBuild pFill pRow pLinear pPowers pRank pOffset : ℕ}
    (hmain : P[pMain]? = some (body pLeaf))
    (hLeaf : P[pLeaf]? = some (LightSignedLeaf.body pLookup pSign))
    (hLookup : P[pLookup]? = some (LightStageLookup.body pSize pAddress))
    (hSign : P[pSign]? = some LightSign.body)
    (hSize : P[pSize]? = some (LightDownsetSize.body pSetup pOffset))
    (hAddress : P[pAddress]? = some (LightDownsetAddress.body pSetup pOffset))
    (C : LightSubsetSetup.Procs P pSetup pBuild pFill pRow pLinear pPowers pRank)
    (hOffset : P[pOffset]? = some LightSubsetOffset.body)
    {μ : ℕ → ℤ} {W cut stage t maskBase baseL baseR work B D d : ℕ}
    (Q preL preR : Finset (Fin W)) (missing : List (Finset (Fin W)))
    (f g : Finset (Fin W) → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hcut : cut ≤ W) (hstage : stage ≤ W)
    (hdataL : baseL+(W+1)*downsetCap W cut ≤ work)
    (hdataR : baseR+(W+1)*downsetCap W cut ≤ work)
    (hmasks : maskBase+missing.length ≤ work)
    (hspace : work+tableSize W+(W+1) ≤ lim.space)
    (hword : (((W+1)*2^(W+1) : ℕ) : ℤ) ≤ lim.word)
    (hproductWord : (((2^stage*B)*(2^stage*D) : ℕ) : ℤ) ≤ lim.word)
    (haccWord : ((missing.length*((2^stage*B)*(2^stage*D)) : ℕ) : ℤ) ≤ lim.word)
    (hdisjL : Disjoint preL Q) (hdisjR : Disjoint preR Q)
    (hcardL : (preL ∪ Q).card ≤ cut) (hcardR : (preR ∪ Q).card ≤ cut)
    (hf : ∀ T, T.card ≤ cut → |f T| ≤ B)
    (hg : ∀ T, T.card ≤ cut → |g T| ≤ D)
    (hvalid : ∀ U ∈ missing, U ⊆ Q ∧ U.card = t)
    (hstoredL : LightZetaStages.StoredThrough μ baseL cut f W)
    (hstoredR : LightZetaStages.StoredThrough μ baseR cut g W)
    (hseg : SegN μ maskBase (missing.map subsetMask))
    (hd : d+W+7 ≤ lim.depth) :
    Meets lim P pMain d
      [W,cut,stage,preL.card,subsetMask preL,preR.card,subsetMask preR,Q.card,subsetMask Q,
        t,missing.length,maskBase,baseL,baseR,work] μ (time W missing.length)
      (fun r μ' => r = (missing.map (term Q preL preR f g stage)).sum ∧ Kept μ μ' work) := by
  have hQcard : Q.card ≤ W := by simpa using Finset.card_le_univ Q
  have hQmask : (subsetMask Q : ℤ) ≤ lim.word := by
    have hp : subsetMask Q ≤ (W+1)*2^(W+1) :=
      (Nat.le_of_lt (subsetMask_isMask Q).1).trans
        ((Nat.pow_le_pow_right (by decide) (by omega)).trans (Nat.le_mul_of_pos_left _ (by omega)))
    exact (by exact_mod_cast hp : (subsetMask Q : ℤ) ≤ (((W+1)*2^(W+1) : ℕ) : ℤ)).trans hword
  have hflagsL (U : Finset (Fin W)) : (preL ∪ (Q \ U)).card ≤ cut :=
    (Finset.card_le_card (Finset.union_subset_union (Finset.Subset.refl preL) Finset.sdiff_subset)).trans hcardL
  have hflagsR (U : Finset (Fin W)) : (preR ∪ (Q \ U)).card ≤ cut :=
    (Finset.card_le_card (Finset.union_subset_union (Finset.Subset.refl preR) Finset.sdiff_subset)).trans hcardR
  have htermBound : ∀ U ∈ missing, |term Q preL preR f g stage U| ≤
      (((2^stage*B)*(2^stage*D) : ℕ) : ℤ) := by
    intro U _
    exact SignedLeaf.abs_value_le f g stage preL preR (Q \ U) hstage (hflagsL U) (hflagsR U) hf hg
  have hacc (j : ℕ) : |partialSum Q preL preR f g stage missing j| ≤ lim.word := by
    have hh := List.abs_sum_take_map_le missing (term Q preL preR f g stage) htermBound j
    exact hh.trans (by simpa only [Nat.cast_mul] using haccWord)
  have haddr {base : ℕ} (hdata : base+(W+1)*downsetCap W cut ≤ work)
      (j : ℕ) (hj : j ≤ W) (S : Finset (Fin W)) (hS : S.card ≤ cut) :
      LightZetaStages.stageBase base (downsetCap W cut) j+subsetRank S < work := by
    have hr := subsetRank_lt hS
    have hm := Nat.mul_le_mul_right (downsetCap W cut) (Nat.succ_le_succ hj)
    unfold LightZetaStages.stageBase
    simp only [Nat.succ_mul] at hm hdata
    omega
  apply Meets.of_body hmain
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine Ends.pieceThen (Ends.for
    (T := missing.length*(LightSignedLeaf.time W+50)+20)
    (Q := Inv μ Q preL preR f g stage missing cut t maskBase baseL baseR work missing.length)
    (Inv μ Q preL preR f g stage missing cut t maskBase baseL baseR work)
    missing.length (LightSignedLeaf.time W+40) ?start ?round ?done ?bound (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))) ?after
  case start =>
    refine ⟨0,μ,?_,SameOn.refl⟩
    simp [update_frame_setLocal,partialSum]
    change frame [(W : ℤ),cut,stage,preL.card,subsetMask preL,preR.card,subsetMask preR,
      Q.card,subsetMask Q,t,missing.length,maskBase,baseL,baseR,work,0,0] =
      frame ([(W : ℤ),cut,stage,preL.card,subsetMask preL,preR.card,subsetMask preR,
      Q.card,subsetMask Q,t,missing.length,maskBase,baseL,baseR,work,0,0] ++ [0])
    exact (frame_append_zeros _ 1).symm
  case round =>
    rintro j _ hj _ ⟨r,μ',rfl,hkeep⟩
    let U := missing[j]
    have hu := hvalid U (List.getElem_mem hj)
    have hstoredL' : LightZetaStages.StoredThrough μ' baseL cut f W := by
      intro i hi S hS
      exact (hkeep _ (haddr hdataL i hi S hS)).trans (hstoredL i hi S hS)
    have hstoredR' : LightZetaStages.StoredThrough μ' baseR cut g W := by
      intro i hi S hS
      exact (hkeep _ (haddr hdataR i hi S hS)).trans (hstoredR i hi S hS)
    have hmask : μ' (maskBase+j) = (subsetMask U : ℤ) := by
      have hr := hseg.getElem (by simpa using hj)
      simp only [List.getElem_map] at hr
      exact (hkeep _ (by omega)).trans hr
    have hcard : (Q \ U).card = Q.card-t := by rw [Finset.card_sdiff_of_subset hu.1,hu.2]
    have hmaskSub := MaskDifference.subsetMask_sdiff_int Q U hu.1
    have hcardInt : (Q.card : ℤ)-(t : ℤ) = ((Q \ U).card : ℤ) := by
      rw [hcard,Int.ofNat_sub (by rw [← hu.2]; exact Finset.card_le_card hu.1)]
    have hc := LightSignedLeaf.meets (d := d+1) hLeaf hLookup hSign hSize hAddress C hOffset
      preL preR (Q \ U) f g hw hcut hstage hdataL hdataR hspace hword hproductWord
      (hdisjL.mono_right Finset.sdiff_subset) (hdisjR.mono_right Finset.sdiff_subset)
      (hflagsL U) (hflagsR U) hf hg hstoredL' hstoredR' (by omega)
    unfold roundBody
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hc ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hmask, hmaskSub, hcardInt, LightSignedLeaf.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hmask, hmaskSub, hcardInt, LightSignedLeaf.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hmask, hmaskSub, hcardInt, LightSignedLeaf.time] <;> omega)
      on_goal -1 => (rintro res μ₁ ⟨hres,hnewKeep⟩; try with_unfolding_none refine Ends.skip ?_))
    have hnext := abs_le.mp (hacc (j+1))
    have hsum : partialSum Q preL preR f g stage missing j+term Q preL preR f g stage U =
        partialSum Q preL preR f g stage missing (j+1) :=
      (partialSum_succ Q preL preR f g stage missing hj).symm
    have hres' : res = term Q preL preR f g stage U := hres
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (partialSum Q preL preR f g stage missing (j+1)) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hres', hsum, LightSignedLeaf.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hres', hsum, LightSignedLeaf.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hres', hsum, LightSignedLeaf.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨by simp,res,μ₁,?_,hkeep.trans hnewKeep⟩
    simp [update_frame_setLocal]
  case done =>
    intro σ _ h
    exact h
  case bound =>
    rintro j _ hj _ ⟨r,μ',rfl,_⟩
    ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
  case after =>
    rintro _ ⟨r,μ',rfl,hkeep⟩
    have ha := abs_le.mp (hacc missing.length)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen ((missing.map (term Q preL preR f g stage)).sum) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, partialSum_length, ]; first | omega | (ring_nf; omega)) | omega | (simp [partialSum_length] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, partialSum_length] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨by simp,hkeep⟩

def program : Program :=
  [body 1,LightSignedLeaf.body 2 13,LightStageLookup.body 3 4,
    LightDownsetSize.body 5 12,LightDownsetAddress.body 5 12,
    LightSubsetSetup.body 6 10 11,buildBody 7 8,fillBody,rowBody 9,
    LightArray.linearBody,powTableBody,rankBody 11,LightSubsetOffset.body,LightSign.body]

theorem program_procs : LightSubsetSetup.Procs program 5 6 7 8 9 10 11 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem program_meets {μ : ℕ → ℤ} {W cut stage t maskBase baseL baseR work B D d : ℕ}
    (Q preL preR : Finset (Fin W)) (missing : List (Finset (Fin W)))
    (f g : Finset (Fin W) → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hcut : cut ≤ W) (hstage : stage ≤ W)
    (hdataL : baseL+(W+1)*downsetCap W cut ≤ work)
    (hdataR : baseR+(W+1)*downsetCap W cut ≤ work)
    (hmasks : maskBase+missing.length ≤ work)
    (hspace : work+tableSize W+(W+1) ≤ lim.space)
    (hword : (((W+1)*2^(W+1) : ℕ) : ℤ) ≤ lim.word)
    (hproductWord : (((2^stage*B)*(2^stage*D) : ℕ) : ℤ) ≤ lim.word)
    (haccWord : ((missing.length*((2^stage*B)*(2^stage*D)) : ℕ) : ℤ) ≤ lim.word)
    (hdisjL : Disjoint preL Q) (hdisjR : Disjoint preR Q)
    (hcardL : (preL ∪ Q).card ≤ cut) (hcardR : (preR ∪ Q).card ≤ cut)
    (hf : ∀ T, T.card ≤ cut → |f T| ≤ B)
    (hg : ∀ T, T.card ≤ cut → |g T| ≤ D)
    (hvalid : ∀ U ∈ missing, U ⊆ Q ∧ U.card = t)
    (hstoredL : LightZetaStages.StoredThrough μ baseL cut f W)
    (hstoredR : LightZetaStages.StoredThrough μ baseR cut g W)
    (hseg : SegN μ maskBase (missing.map subsetMask))
    (hd : d+W+7 ≤ lim.depth) :
    Meets lim program 0 d
      [W,cut,stage,preL.card,subsetMask preL,preR.card,subsetMask preR,Q.card,subsetMask Q,
        t,missing.length,maskBase,baseL,baseR,work] μ (time W missing.length)
      (fun r μ' => r = (missing.map (term Q preL preR f g stage)).sum ∧ Kept μ μ' work) :=
  meets rfl rfl rfl rfl rfl rfl program_procs rfl Q preL preR missing f g hw hcut hstage
    hdataL hdataR hmasks hspace hword hproductWord haccWord hdisjL hdisjR hcardL hcardR hf hg
    hvalid hstoredL hstoredR hseg hd

theorem time_bound (W n : ℕ) : time W n ≤ 5900*(W+1)^2*(n+1) := by
  have ht := LightSignedLeaf.time_bound W
  have hp : 1 ≤ (W+1)^2 := Nat.one_le_pow' 2 W
  unfold time
  nlinarith

end ThreeSum.LightLeafSum
end

section
/-! unit: Submission.ThreeSum.LightQueryWeights (from Submission/Submission/ThreeSum/LightQueryWeights.lean) -/

/-!
# Constructing the compact coordinate-weight table of a query mask

A width-sized scan tests each bit using the checked deletion routine and
appends the corresponding power of two. The output has one cell per set
bit, while the available buffer and scratch are only linear in the width.
-/

namespace ThreeSum.LightQueryWeights

open Light ThreeSum.SubsetAddress ThreeSum.MaskErase ThreeSum.LightSubsetAddress
open QueryCoordinates

variable {lim : Limits} {P : Program}

def roundBody (pErase : ℕ) : Stmt :=
  (Stmt.seq (
  .call pErase [v 0,v 6,v 1,v 0,v 3] 7 ) (
  .ite ((Cond.lt (v 7 ) ( v 1)))
    ((Stmt.seq (.store ((Expr.op Op.add (v 2 ) ( v 5))) (M ((Expr.op Op.add (v 3 ) ( v 6)))) ) ( .set 5 ((Expr.op Op.add (v 5 ) ( k 1))))))
    .skip
))

/-- Arguments: ambient width, query mask, output base, power scratch base. -/
def body (pPowers pErase : ℕ) : Stmt :=
  (Stmt.seq (
  .call pPowers [v 3,(Expr.op Op.add (v 0 ) ( k 1)),k 2] 4 ) (Stmt.seq (
  .set 5 (k 0) ) (Stmt.seq (
  .for 6 (v 0) (roundBody pErase) ) (
  .set 0 (v 5)
))))

def time (W : ℕ) : ℕ := powTableTime (W+1)+W*(LightMaskErase.time W+100)+100

def Inv {W : ℕ} (μ : ℕ → ℤ) (Q : Finset (Fin W))
    (dst work : ℕ) (powRet : ℤ) (j : ℕ) (σ : State) : Prop :=
  ∃ (r : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame [W,subsetMask Q,dst,work,powRet,(positions Q j).length,j,r],μ'⟩ ∧
    SegN μ' dst (selectedPowers Q j) ∧ Powers μ' work W ∧
    KeptBut μ μ' work dst W

theorem meets {pMain pPowers pErase : ℕ}
    (hmain : P[pMain]? = some (body pPowers pErase))
    (hPowers : P[pPowers]? = some powTableBody)
    (hErase : P[pErase]? = some (LightMaskErase.body pErase))
    {μ : ℕ → ℤ} {W dst work d : ℕ} (Q : Finset (Fin W))
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hdst : dst+W ≤ work)
    (hspace : work+(W+1) ≤ lim.space)
    (hword : ((2^(W+1) : ℕ) : ℤ) ≤ lim.word)
    (hd : d+W+1 ≤ lim.depth) :
    Meets lim P pMain d [W,subsetMask Q,dst,work] μ (time W)
      (fun r μ' => r = (Q.card : ℤ) ∧
        SegN μ' dst (selectedPowers Q W) ∧ Powers μ' work W ∧
        KeptBut μ μ' work dst W) := by
  have hbase : (2 : ℤ) ≤ lim.word := by
    have hh : (2^1 : ℕ) ≤ 2^(W+1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact (by exact_mod_cast hh : (2 : ℤ) ≤ ((2^(W+1) : ℕ) : ℤ)).trans hword
  apply Meets.of_body hmain
  unfold body time
  have hp := powTable_meets (d := d+1) (μ := μ) (dst := work)
    (L := W+1) (b := 2) hPowers hw hspace (by
      intro i hi
      have hh : (2^i : ℕ) ≤ 2^(W+1) := Nat.pow_le_pow_right (by decide) hi
      exact (by exact_mod_cast hh : ((2^i : ℕ) : ℤ) ≤ ((2^(W+1) : ℕ) : ℤ)).trans hword)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hp _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hp ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, powTableTime, LightMaskErase.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [powTableTime, LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, powTableTime, LightMaskErase.time] <;> omega)
      on_goal -1 => (rintro powRet μ₁ ⟨hpow,hkept⟩; try with_unfolding_none refine Ends.skip ?_))
  have hpowers := powers_of_segment hpow
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, powTableTime, LightMaskErase.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [powTableTime, LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, powTableTime, LightMaskErase.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine Ends.pieceThen (Ends.for
    (T := W*(LightMaskErase.time W+80)+20)
    (Q := Inv μ Q dst work powRet W)
    (Inv μ Q dst work powRet) W (LightMaskErase.time W+60)
    ?start ?round ?done ?bound (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))) ?after
  case start =>
    refine ⟨0,μ₁,?_,by simp [SegN],hpowers,?_⟩
    · simp [update_frame_setLocal]
      change frame [(W : ℤ),subsetMask Q,dst,work,powRet,0,0] =
        frame ([(W : ℤ),subsetMask Q,dst,work,powRet,0,0] ++ [0])
      exact (frame_append_zeros _ 1).symm
    · intro i hi
      exact hkept i (Or.inl hi.1)
  case round =>
    rintro j _ hj _ ⟨r,μ',rfl,hseg,hpowers',hkeep⟩
    have hcBound := positions_length_le Q j
    have hc := LightMaskErase.meets hErase μ' hw hspace hword hpowers'
      W j (subsetMask Q) le_rfl (Nat.le_of_lt hj) (subsetMask_isMask Q).1
      (d+1) (by omega)
    unfold roundBody
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hc ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskErase.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightMaskErase.time] <;> omega)
      on_goal -1 => (rintro erased μ₂ ⟨herased,hmem⟩; try with_unfolding_none refine Ends.skip ?_))
    subst μ₂
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.iteIffThen ((eraseMask W j (subsetMask Q) : ℤ) < (subsetMask Q : ℤ)) (fun hbit => ?_) (fun hnbit => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, herased, LightMaskErase.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [herased, LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, herased, LightMaskErase.time] <;> omega)
      all_goals repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
    · have ha : (⟨j,hj⟩ : Fin W) ∈ Q :=
        (eraseMask_lt_iff Q ⟨j,hj⟩).mp (by exact_mod_cast hbit)
      have hnat : j ∈ natPositions Q := Finset.mem_map.mpr ⟨⟨j,hj⟩,ha,rfl⟩
      have hnext := selectedPowers_succ Q j
      rw [if_pos hnat] at hnext
      have hlen : (positions Q (j+1)).length = (positions Q j).length+1 := by
        rw [positions_succ,if_pos hnat]
        simp
      have hread := hpowers' j (Nat.le_of_lt hj)
      have hvalWord : ((2^j : ℕ) : ℤ) ≤ lim.word := by
        have hh : (2^j : ℕ) ≤ 2^(W+1) := Nat.pow_le_pow_right (by decide) (by omega)
        exact (by exact_mod_cast hh : ((2^j : ℕ) : ℤ) ≤ ((2^(W+1) : ℕ) : ℤ)).trans hword
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (dst+(positions Q j).length) (2^j : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskErase.time, hread, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightMaskErase.time, hread] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightMaskErase.time, hread] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen ((positions Q j).length+1 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskErase.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightMaskErase.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      refine ⟨by simp,erased,
        Function.update μ' (dst+(positions Q j).length) ((2^j : ℕ) : ℤ),?_,?_,?_,?_⟩
      · simp [update_frame_setLocal,hlen]
      · rw [hnext]
        simpa only [selectedPowers_length] using SegN.snoc hseg (2^j)
      · intro i hi
        change Function.update μ' (dst+(positions Q j).length) ((2^j : ℕ) : ℤ) (work+i) = _
        rw [Function.update_of_ne (by omega)]
        exact hpowers' i hi
      · intro i hi
        change Function.update μ' (dst+(positions Q j).length) ((2^j : ℕ) : ℤ) i = _
        rw [Function.update_of_ne (by omega)]
        exact hkeep i hi
    · have ha : (⟨j,hj⟩ : Fin W) ∉ Q := by
        intro hh
        exact hnbit (by exact_mod_cast (eraseMask_lt_iff Q ⟨j,hj⟩).mpr hh)
      have hnat : j ∉ natPositions Q := by
        intro hh
        obtain ⟨i,hi,hij⟩ := Finset.mem_map.mp hh
        exact ha ((Fin.ext hij : i = ⟨j,hj⟩) ▸ hi)
      have hpos : positions Q (j+1) = positions Q j := by
        rw [positions_succ,if_neg hnat,List.append_nil]
      have hnext : selectedPowers Q (j+1) = selectedPowers Q j := by
        rw [selectedPowers_succ,if_neg hnat,List.append_nil]
      apply Ends.skip
      refine ⟨by simp,erased,μ',?_,?_,hpowers',hkeep⟩
      · simp [update_frame_setLocal,hpos]
      · rwa [hnext]
  case done =>
    intro σ _ h
    exact h
  case bound =>
    rintro j _ hj _ ⟨r,μ',rfl,hseg,hpowers',hkeep⟩
    ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
  case after =>
    rintro _ ⟨r,μ',rfl,hseg,hpowers',hkeep⟩
    have hc := positions_length_le Q W
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (Q.card : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, positions_length, ]; first | omega | (ring_nf; omega)) | omega | (simp [positions_length] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, positions_length] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨by simp,hseg,hpowers',hkeep⟩

def program : Program := [body 1 2,powTableBody,LightMaskErase.body 2]

theorem program_meets {μ : ℕ → ℤ} {W dst work d : ℕ}
    (Q : Finset (Fin W))
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hdst : dst+W ≤ work)
    (hspace : work+(W+1) ≤ lim.space)
    (hword : ((2^(W+1) : ℕ) : ℤ) ≤ lim.word)
    (hd : d+W+1 ≤ lim.depth) :
    Meets lim program 0 d [W,subsetMask Q,dst,work] μ (time W)
      (fun r μ' => r = (Q.card : ℤ) ∧
        SegN μ' dst (selectedPowers Q W) ∧ Powers μ' work W ∧
        KeptBut μ μ' work dst W) :=
  meets rfl rfl rfl Q hw hdst hspace hword hd

theorem weights_of_segment {μ : ℕ → ℤ} {W dst : ℕ} {Q : Finset (Fin W)}
    (hseg : SegN μ dst (selectedPowers Q W)) :
    LightWeightedEnumeration.Weights μ dst Q.card (weights Q) := by
  intro i hi
  have hi' : i < (selectedPowers Q W).length := by simpa using hi
  simpa only [weights,List.getD_eq_getElem _ _ hi',List.getElem?_eq_getElem hi',Option.getD_some]
    using hseg.read hi'

theorem time_bound (W : ℕ) : time W ≤ 500*(W+1)^2 := by
  unfold time powTableTime LightMaskErase.time
  nlinarith

end ThreeSum.LightQueryWeights
end

section
/-! unit: Submission.ThreeSum.LightQueryEnumeration (from Submission/Submission/ThreeSum/LightQueryEnumeration.lean) -/

/-!
# A complete output-sensitive subset enumerator inside an arbitrary query mask

The routine constructs its own compact coordinate weights, then invokes
the existing recursion on the number of selected coordinates. Every emitted
word is already a global mask; no ambient layer or Boolean cube is scanned.
-/

namespace ThreeSum.LightQueryEnumeration

open Light ThreeSum.SubsetAddress ThreeSum.LightSubsetAddress QueryCoordinates

variable {lim : Limits} {P : Program}

/-- Arguments: ambient width, query mask, missing cardinality, output base, scratch. -/
def body (pWeights pEnum : ℕ) : Stmt :=
  (Stmt.seq (
  .set 5 ((Expr.op Op.add (Expr.op Op.add (v 4 ) ( v 0 )) ( k 1))) ) (Stmt.seq (
  .call pWeights [v 0,v 1,v 4,v 5] 6 ) (
  .call pEnum [v 6,v 2,k 0,v 3,v 4] 0
)))

def time (W c t : ℕ) : ℕ :=
  LightQueryWeights.time W+LightSubsetEnumeration.time c t+60

theorem meets {pMain pWeights pPowers pErase pEnum : ℕ}
    (hmain : P[pMain]? = some (body pWeights pEnum))
    (hweights : P[pWeights]? = some (LightQueryWeights.body pPowers pErase))
    (hpowers : P[pPowers]? = some powTableBody)
    (herase : P[pErase]? = some (LightMaskErase.body pErase))
    (henum : P[pEnum]? = some (LightSubsetEnumeration.body pEnum))
    {μ : ℕ → ℤ} {W t dst work d : ℕ} (Q : Finset (Fin W))
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hspace : work+(2*W+2) ≤ lim.space)
    (hword : ((2^(W+1) : ℕ) : ℤ) ≤ lim.word)
    (ht : t ≤ Q.card+1)
    (hdst : dst+Q.card.choose t ≤ work)
    (hd : d+W+2 ≤ lim.depth) :
    Meets lim P pMain d [W,subsetMask Q,t,dst,work] μ (time W Q.card t)
      (fun r μ' => r = (Q.card.choose t : ℤ) ∧
        SegN μ' dst ((missingSets Q t).map subsetMask) ∧
        LightWeightedEnumeration.Weights μ' work Q.card (weights Q) ∧
        KeptBut μ μ' work dst (Q.card.choose t)) := by
  have hc : Q.card ≤ W := by simpa using Finset.card_le_univ Q
  have hm : (subsetMask Q : ℤ) ≤ lim.word := by
    have hh : subsetMask Q ≤ 2^(W+1) :=
      (Nat.le_of_lt (subsetMask_isMask Q).1).trans
        (Nat.pow_le_pow_right (by decide) (by omega))
    exact (by exact_mod_cast hh : (subsetMask Q : ℤ) ≤ ((2^(W+1) : ℕ) : ℤ)).trans hword
  apply Meets.of_body hmain
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (work+W+1 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightQueryWeights.time, LightSubsetEnumeration.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightQueryWeights.time, LightSubsetEnumeration.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightQueryWeights.time, LightSubsetEnumeration.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  have hbuild := LightQueryWeights.meets (d := d+1) (μ := μ)
    (dst := work) (work := work+W+1) hweights hpowers herase Q
    hw (by omega) (by omega) hword (by omega)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hbuild _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hbuild ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightQueryWeights.time, LightSubsetEnumeration.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightQueryWeights.time, LightSubsetEnumeration.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightQueryWeights.time, LightSubsetEnumeration.time] <;> omega)
      on_goal -1 => (rintro count μ₁ ⟨hcount,hseg,_,hkept₀⟩; try with_unfolding_none refine Ends.skip ?_))
  have hwtable := LightQueryWeights.weights_of_segment hseg
  have henumCall := LightWeightedEnumeration.meets (W := Q.card) (U := subsetMask Q)
    henum hw (by omega) hm Q.card t 0 dst μ₁ le_rfl ht
    (by simp) hdst hwtable (d+1) (by omega)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (henumCall _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen henumCall ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightQueryWeights.time, LightSubsetEnumeration.time, hcount, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightQueryWeights.time, LightSubsetEnumeration.time, hcount] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightQueryWeights.time, LightSubsetEnumeration.time, hcount] <;> omega)
      on_goal -1 => (rintro res μ₂ ⟨hres,hout,hkept₁⟩; try with_unfolding_none refine Ends.skip ?_))
  refine ⟨by simpa using hres,?_,?_,?_⟩
  · simpa only [output_missingSets] using hout
  · intro i hi
    change μ₂ (work+i) = _
    rw [hkept₁ (work+i) (Or.inr (by omega))]
    exact hwtable i hi
  · intro i hi
    exact (hkept₁ i hi.2).trans (hkept₀ i ⟨by omega,Or.inl hi.1⟩)

def program : Program :=
  [body 1 4,LightQueryWeights.body 2 3,powTableBody,
    LightMaskErase.body 3,LightSubsetEnumeration.body 4]

theorem program_meets {μ : ℕ → ℤ} {W t dst work d : ℕ}
    (Q : Finset (Fin W))
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hspace : work+(2*W+2) ≤ lim.space)
    (hword : ((2^(W+1) : ℕ) : ℤ) ≤ lim.word)
    (ht : t ≤ Q.card+1)
    (hdst : dst+Q.card.choose t ≤ work)
    (hd : d+W+2 ≤ lim.depth) :
    Meets lim program 0 d [W,subsetMask Q,t,dst,work] μ (time W Q.card t)
      (fun r μ' => r = (Q.card.choose t : ℤ) ∧
        SegN μ' dst ((missingSets Q t).map subsetMask) ∧
        LightWeightedEnumeration.Weights μ' work Q.card (weights Q) ∧
        KeptBut μ μ' work dst (Q.card.choose t)) :=
  meets rfl rfl rfl rfl rfl Q hw hspace hword ht hdst hd

theorem time_bound {W c t : ℕ} (hc : c ≤ W) :
    time W c t ≤ 1400*(W+1)^2*(c.choose t+1) := by
  have hbuild := LightQueryWeights.time_bound W
  have he := LightSubsetEnumeration.time_bound c t
  unfold time
  have hpoly : (4*c+1)*c.choose t+1 ≤ 4*(W+1)^2*(c.choose t+1) := by
    have hW : W+1 ≤ (W+1)^2 := by nlinarith
    nlinarith
  nlinarith [Nat.one_le_pow' 2 W]

end ThreeSum.LightQueryEnumeration
end


