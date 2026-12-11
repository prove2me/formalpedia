-- Prove2me | Definitions.hex_18.hex_d2.Def_ThreeSumFull09fix2
-- name    : ThreeSumFull09fix2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T01:15:38.226291+00:00
-- url     : https://prove2.me/theorems/18d2b186-6289-59a2-b98b-39b535a75d7a
-- title:
--   ThreeSumFull09fix2
-- statement:
--   ThreeSumFull09fix2 following staged handoff wave6/threesum/handoffs/threesum/09fix2/chunk_09fix2.lean. Three-sum full-closure chunk 09fix2 continuing the ThreeSumFull sequence; predecessor ThreeSumFull08fix2 is now published (job e59e8b5d PUBLISHED tid d9fb2a97-a6fa-57c6-a9be-42fb737ffd97, run158 GET-once). Prelude-free (count 0 recomputed run158); imports Def_ThreeSumFull08fix2. Sandbox-validated under Lean v4.33.1 (build_09fix2_cont7.log RESULT exit=0 + gate158 own rebuild EXIT0).
-- source:
--   Local v4.33.1 port; see wave6/threesum/handoffs/threesum/09fix2/chunk_09fix2.lean (gate run158).

import Definitions.hex_d9.hex_fb.Def_ThreeSumFull08fix2
import Mathlib
import Mathlib.Data.Finset.Range
import Mathlib.Data.List.Range

set_option autoImplicit false

section
/-! unit: Submission.ThreeSum.LightLocalCoverTransport (from Submission/Submission/ThreeSum/LightLocalCoverTransport.lean) -/

/-!
# Exact transport of the Boolean greedy schedule

Relabeling targets by a bijection preserves every score. Mapping the
candidate list in its existing order then preserves the first-maximum tie
rule and the complete choice list, including repeated occurrences.
-/

namespace ThreeSum.LightLocalCoverTransport

open Finset

variable {Ω U : Type*} [Inhabited Ω] [DecidableEq U]

theorem choices_map
    (matrix : ℕ → ℕ → ℕ) (candidate : ℕ → Ω) (target : ℕ → U)
    (covers : Ω → U → Prop) [DecidableRel covers]
    {rows cols : ℕ} (hrows : 0 < rows)
    (hinj : Set.InjOn target (range cols))
    (hcover : ∀ i, ∀ j < cols, BooleanGreedy.covers matrix i j ↔ covers (candidate i) (target j))
    (rounds : ℕ) :
    (BooleanGreedy.choices matrix rows cols rounds).map candidate =
      Cover.greedyChoices ((List.range rows).map candidate) covers
        ((range cols).image target) rounds := by
  have hscore (old : Finset ℕ) (hold : old ⊆ range cols) (i : ℕ) :
      ((old.image target).filter (covers (candidate i))).card =
        (old.filter (BooleanGreedy.covers matrix i)).card := by
    rw [filter_image]
    have hfilter : (old.filter fun j => covers (candidate i) (target j)) =
        old.filter (BooleanGreedy.covers matrix i) := by
      apply filter_congr
      intro j hj
      exact (hcover i j (mem_range.mp (hold hj))).symm
    rw [hfilter]
    apply card_image_of_injOn
    intro a ha b hb he
    exact hinj (hold (mem_filter.mp ha).1) (hold (mem_filter.mp hb).1) he
  have hselect (old : Finset ℕ) (hold : old ⊆ range cols) :
      Cover.selectMap ((List.range rows).map candidate) covers (old.image target) =
        candidate (Cover.selectMap (List.range rows) (BooleanGreedy.covers matrix) old) := by
    unfold Cover.selectMap
    rw [IndexedGreedy.argmax_map]
    have hf : (fun x => ((old.image target).filter (covers x)).card) ∘ candidate =
        (fun i => (old.filter (BooleanGreedy.covers matrix i)).card) := by
      funext i
      exact hscore old hold i
    rw [hf,IndexedGreedy.argmax_range _ hrows]
    rfl
  have hstates : ∀ t,
      (BooleanGreedy.state matrix rows cols t).image target =
        Cover.greedyState ((List.range rows).map candidate) covers ((range cols).image target) t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      change ((BooleanGreedy.state matrix rows cols t).filter
          (fun j => ¬BooleanGreedy.covers matrix (BooleanGreedy.choice matrix rows cols t) j)).image target =
        (Cover.greedyState ((List.range rows).map candidate) covers ((range cols).image target) t).filter
          (fun u => ¬covers (Cover.selectMap ((List.range rows).map candidate) covers
            (Cover.greedyState ((List.range rows).map candidate) covers ((range cols).image target) t)) u)
      rw [← ih,hselect _ (BooleanGreedy.state_subset matrix rows cols t),filter_image]
      apply congrArg (Finset.image target)
      apply filter_congr
      intro j hj
      exact not_congr (hcover _ j (mem_range.mp (BooleanGreedy.state_subset matrix rows cols t hj)))
  induction rounds with
  | zero => rfl
  | succ t ih =>
    change (BooleanGreedy.choices matrix rows cols t ++ [BooleanGreedy.choice matrix rows cols t]).map candidate =
      Cover.greedyChoices ((List.range rows).map candidate) covers ((range cols).image target) t ++
        [Cover.selectMap ((List.range rows).map candidate) covers
          (Cover.greedyState ((List.range rows).map candidate) covers ((range cols).image target) t)]
    rw [List.map_append,List.map_singleton,ih,← hstates t,
      hselect _ (BooleanGreedy.state_subset matrix rows cols t)]
    rfl

end ThreeSum.LightLocalCoverTransport
end

section
/-! unit: Submission.ThreeSum.LightHashHistogram (from Submission/Submission/ThreeSum/LightHashHistogram.lean) -/

/-!
# One-hot mask hashes through actual residues and bucket counts

The complete wrapper constructs raw hashes, canonical residue codes, and
the histogram. Both code and histogram arrays are retained for the later
pair-trimming pass; every earlier input cell is preserved.
-/

namespace ThreeSum.LightHashHistogram

open Light

def code (L p : ℕ) (mask w0 w1 : ℕ → ℕ) (i : ℕ) : ℕ :=
  LightResidues.residue p 1 (OneHotMask.eval w0 w1 L (mask i) : ℤ)

def body (pHashes pResidues pHist : ℕ) : Stmt :=
  (Stmt.seq (
  .call pHashes [v 0,v 1,v 2,v 5,v 6,v 7,v 9] 10 ) (Stmt.seq (
  .call pResidues [v 2,v 3,v 5,v 8,v 9,k 1] 10 ) (
  .call pHist [v 3,v 4,v 5,v 8] 10
)))

def time (L n p U : ℕ) : ℕ := LightMaskHashes.time L n+
  LightResidues.residuesTime n (L*U)+LightHistogram.histogramTime n p+100

def word (L p U : ℕ) : ℕ := LightOneHot.word L U+4*(L*U)+4*p+16

def space (work L U : ℕ) : ℕ := work+max (L+1) (Nat.log 2 (L*U+1)+2)

structure Procs (P : Program) (pMain : ℕ) where
  pHashes : ℕ
  pPowers : ℕ
  pOneHot : ℕ
  pResidues : ℕ
  pEmod : ℕ
  pHist : ℕ
  pFill : ℕ
  hashes : P[pHashes]? = some (LightMaskHashes.body pPowers pOneHot)
  powers : P[pPowers]? = some powTableBody
  onehot : P[pOneHot]? = some (LightOneHot.body pOneHot)
  residues : P[pResidues]? = some (LightResidues.residuesBody pEmod)
  emod : P[pEmod]? = some emodBody
  hist : P[pHist]? = some (LightHistogram.histogramBody pFill)
  fill : P[pFill]? = some fillBody
  main : P[pMain]? = some (body pHashes pResidues pHist)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem Procs.meets {pMain : ℕ} (S : Procs P pMain)
    {μ : ℕ → ℤ} {L masks raw codes hist n src0 src1 p work U : ℕ}
    (mask w0 w1 : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+L+2 ≤ lim.depth)
    (hp : 0 < p) (hspace : space work L U ≤ lim.space)
    (hmasks : masks+n ≤ raw) (hsrc0 : src0+L ≤ raw) (hsrc1 : src1+L ≤ raw)
    (hraw : raw+n ≤ codes) (hcodes : codes+n ≤ hist) (hhist : hist+p ≤ work)
    (hword : (word L p U : ℤ) ≤ lim.word)
    (hmaskRead : ∀ i < n, μ (masks+i) = (mask i : ℤ))
    (hmaskLt : ∀ i < n, mask i < 2^L)
    (hread0 : ∀ i < L, μ (src0+i) = (w0 i : ℤ))
    (hread1 : ∀ i < L, μ (src1+i) = (w1 i : ℤ))
    (hbound0 : ∀ i < L, w0 i ≤ U) (hbound1 : ∀ i < L, w1 i ≤ U) :
    Meets lim P pMain d [L,masks,raw,codes,hist,n,src0,src1,p,work] μ (time L n p U)
      (fun _ μ' =>
        (∀ i < n, μ' (codes+i) = (code L p mask w0 w1 i : ℤ)) ∧
        (∀ r < p, μ' (hist+r) = (LightHistogram.count (code L p mask w0 w1) r n : ℤ)) ∧
        Kept μ μ' raw) := by
  have hspow : work+(L+1) ≤ lim.space :=
    (Nat.add_le_add_left (le_max_left _ _) work).trans hspace
  have hsmod : work+(Nat.log 2 (L*U+1)+2) ≤ lim.space :=
    (Nat.add_le_add_left (le_max_right _ _) work).trans hspace
  have hsw : work ≤ lim.space := by omega
  have hhashWord : (LightOneHot.word L U : ℤ) ≤ lim.word := by
    have hh : LightOneHot.word L U ≤ word L p U := by unfold word; omega
    exact (Int.ofNat_le.mpr hh).trans hword
  have hmodWord : (4*(L*U : ℕ)+4*p+16 : ℤ) ≤ lim.word := by
    have hh : 4*(L*U)+4*p+16 ≤ word L p U := by unfold word; omega
    exact (by exact_mod_cast hh : (4*(L*U : ℕ)+4*p+16 : ℤ) ≤ (word L p U : ℤ)).trans hword
  apply Meets.of_body S.main
  unfold body time
  have hh := LightMaskHashes.meets (d := d+1) (μ := μ) (L := L) (masks := masks)
    (dst := raw) (n := n) (src0 := src0) (src1 := src1) (work := work) (U := U)
    S.hashes S.powers S.onehot mask w0 w1 hw (by omega) hspow hmasks hsrc0 hsrc1
    (by omega) hhashWord hmaskRead hmaskLt hread0 hread1 hbound0 hbound1
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hh _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hh ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskHashes.time, LightOneHot.time, LightResidues.residuesTime, LightResidues.residueBudget, LightHistogram.histogramTime, LightHistogram.countTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightMaskHashes.time, LightOneHot.time, LightResidues.residuesTime, LightResidues.residueBudget, LightHistogram.histogramTime, LightHistogram.countTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightMaskHashes.time, LightOneHot.time, LightResidues.residuesTime, LightResidues.residueBudget, LightHistogram.histogramTime, LightHistogram.countTime] <;> omega)
      on_goal -1 => (rintro v μ₁ ⟨rawValues,_,kept₁⟩; try with_unfolding_none refine Ends.skip ?_))
  have hrawBound : ∀ i < n, |μ₁ (raw+i)| ≤ ((L*U : ℕ) : ℤ) := by
    intro i hi
    rw [rawValues i hi,abs_of_nonneg (Int.natCast_nonneg _)]
    exact Int.ofNat_le.mpr (OneHotMask.eval_le (m := mask i) hbound0 hbound1)
  have hr := LightResidues.residues_meets (d := d+1) (μ := μ₁)
    (src := raw) (dst := codes) (n := n) (p := p) (work := work) (U := L*U) (c := 1)
    S.residues S.emod hw (by omega) hp (by omega) (by omega) hsmod (Or.inl hraw)
    (by norm_num) hmodWord hrawBound
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hr _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hr ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskHashes.time, LightOneHot.time, LightResidues.residuesTime, LightResidues.residueBudget, LightHistogram.histogramTime, LightHistogram.countTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightMaskHashes.time, LightOneHot.time, LightResidues.residuesTime, LightResidues.residueBudget, LightHistogram.histogramTime, LightHistogram.countTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightMaskHashes.time, LightOneHot.time, LightResidues.residuesTime, LightResidues.residueBudget, LightHistogram.histogramTime, LightHistogram.countTime] <;> omega)
      on_goal -1 => (rintro v μ₂ ⟨residueValues,kept₂⟩; try with_unfolding_none refine Ends.skip ?_))
  have hcodeValues : ∀ i < n, μ₂ (codes+i) = (code L p mask w0 w1 i : ℤ) := by
    intro i hi
    rw [residueValues i hi,rawValues i hi]
    rfl
  have hcodeLt : ∀ i < n, code L p mask w0 w1 i < p := by
    intro i hi
    exact LightResidues.residue_lt hp 1 _
  have hh := LightHistogram.histogram_meets (d := d+1) (μ := μ₂)
    (src := codes) (dst := hist) (n := n) (p := p) S.hist S.fill
    (code L p mask w0 w1) hw (by omega) (by omega) (by omega) (Or.inl hcodes)
    hcodeValues hcodeLt
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hh _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hh ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskHashes.time, LightOneHot.time, LightResidues.residuesTime, LightResidues.residueBudget, LightHistogram.histogramTime, LightHistogram.countTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightMaskHashes.time, LightOneHot.time, LightResidues.residuesTime, LightResidues.residueBudget, LightHistogram.histogramTime, LightHistogram.countTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightMaskHashes.time, LightOneHot.time, LightResidues.residuesTime, LightResidues.residueBudget, LightHistogram.histogramTime, LightHistogram.countTime] <;> omega)
      on_goal -1 => (rintro v μ₃ ⟨counts,kept₃⟩; try with_unfolding_none refine Ends.skip ?_))
  refine ⟨?_,counts,?_⟩
  · intro i hi
    change μ₃ (codes+i) = _
    rw [kept₃ _ (Or.inl (by omega))]
    exact hcodeValues i hi
  · intro a ha
    change μ₃ a = μ a
    rw [kept₃ _ (Or.inl (by omega)),kept₂ _ ⟨by omega,Or.inl (by omega)⟩]
    exact kept₁ a ⟨by omega,Or.inl ha⟩

def program : Program :=
  [body 1 4 6,LightMaskHashes.body 2 3,powTableBody,LightOneHot.body 3,
    LightResidues.residuesBody 5,emodBody,LightHistogram.histogramBody 7,fillBody]

def programProcs : Procs program 0 := ⟨1,2,3,4,5,6,7,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end ThreeSum.LightHashHistogram
end

section
/-! unit: Submission.ThreeSum.LocalMaskHashes (from Submission/Submission/ThreeSum/LocalMaskHashes.lean) -/

/-!
# Exact hash codes and bucket counts for enumerated local vertices

The finite graph used in the moment proof is identified with the literal
mask list consumed by the machine.  In particular, the machine histogram
counts exactly the graph's endpoint buckets, including multiplicities.
-/

namespace ThreeSum.LocalMaskHashes

open Finset LocalMaskGraph LocalHashMoments LocalCoverBounds

variable {h L k : ℕ}

def coeff (b : Bool) (w : Weight L (LocalField h)) : ℕ → ℕ :=
  OneHotMask.extend (fun i => (w (i,b)).val)

theorem coeff_lt (b : Bool) (w : Weight L (LocalField h)) {i : ℕ} (hi : i < L) :
    coeff b w i < localPrime h := by
  simp only [coeff,OneHotMask.extend,hi, dite_true]
  exact ZMod.val_lt _

def leftCode (w : Weight L (LocalField h)) (k i : ℕ) : ℕ :=
  LightHashHistogram.code L (localPrime h) (maskAt L k) (coeff false w) (coeff true w) i

def rightCode (w : Weight L (LocalField h)) (k i : ℕ) : ℕ :=
  LightHashHistogram.code L (localPrime h) (maskAt L k) (coeff true w) (coeff false w) i

theorem leftCode_lt (w : Weight L (LocalField h)) (k i : ℕ) :
    leftCode w k i < localPrime h := by
  unfold leftCode LightHashHistogram.code
  exact LightResidues.residue_lt (localPrime_pos h) 1 _

theorem rightCode_lt (w : Weight L (LocalField h)) (k i : ℕ) :
    rightCode w k i < localPrime h := by
  unfold rightCode LightHashHistogram.code
  exact LightResidues.residue_lt (localPrime_pos h) 1 _

theorem leftCode_cast (w : Weight L (LocalField h)) {i : ℕ}
    (hi : i < LocalMaskGraph.vertexCount L k) :
    (leftCode w k i : LocalField h) =
      HashFamily.hashValue w (LocalGraph.leftWord (setAt L k i)) := by
  unfold leftCode LightHashHistogram.code coeff
  rw [LightResidueHistogram.residue_zmod (localPrime_pos h),one_mul,
    ← subsetMask_setAt hi,OneHotMask.eval_rawLeft,GlobalEncoding.rawHash_cast]

theorem rightCode_cast (w : Weight L (LocalField h)) {i : ℕ}
    (hi : i < LocalMaskGraph.vertexCount L k) :
    (rightCode w k i : LocalField h) =
      HashFamily.hashValue w (LocalGraph.rightWord (setAt L k i)) := by
  unfold rightCode LightHashHistogram.code coeff
  rw [LightResidueHistogram.residue_zmod (localPrime_pos h),one_mul,
    ← subsetMask_setAt hi,OneHotMask.eval_rawRight,GlobalEncoding.rawHash_cast]

theorem leftCode_val (w : Weight L (LocalField h)) {i : ℕ}
    (hi : i < LocalMaskGraph.vertexCount L k) :
    leftCode w k i = (HashFamily.hashValue w (LocalGraph.leftWord (setAt L k i))).val := by
  have he := congrArg ZMod.val (leftCode_cast w hi)
  simpa only [ZMod.val_natCast_of_lt (leftCode_lt w k i)] using he

theorem rightCode_val (w : Weight L (LocalField h)) {i : ℕ}
    (hi : i < LocalMaskGraph.vertexCount L k) :
    rightCode w k i = (HashFamily.hashValue w (LocalGraph.rightWord (setAt L k i))).val := by
  have he := congrArg ZMod.val (rightCode_cast w hi)
  simpa only [ZMod.val_natCast_of_lt (rightCode_lt w k i)] using he

theorem indexed_bucket_count (w : Weight L (LocalField h))
    (shape : Finset (Fin L) → (Fin L → Bool)) (hinj : Function.Injective shape)
    (code : ℕ → ℕ)
    (hcodeLt : ∀ i < LocalMaskGraph.vertexCount L k, code i < localPrime h)
    (hcode : ∀ i < LocalMaskGraph.vertexCount L k,
      (code i : LocalField h) = HashFamily.hashValue w (shape (setAt L k i)))
    {r : ℕ} (hr : r < localPrime h) :
    LightHistogram.count code r (LocalMaskGraph.vertexCount L k) =
      HashFamily.bucketSize ((LayerCounts.vertices L k).image shape) w (r : LocalField h) := by
  unfold LightHistogram.count HashFamily.bucketSize
  apply card_bij (fun i _ => shape (setAt L k i))
  · intro i hi
    obtain ⟨hi,hci⟩ := mem_filter.mp hi
    have hi' := mem_range.mp hi
    refine mem_filter.mpr ⟨mem_image.mpr ⟨setAt L k i,
      LayerCounts.mem_vertices.mpr (setAt_card hi'),rfl⟩,?_⟩
    rw [← hcode i hi',hci]
  · intro i hi j hj he
    exact setAt_injective (mem_range.mp (mem_filter.mp hi).1)
      (mem_range.mp (mem_filter.mp hj).1) (hinj he)
  · intro s hs
    obtain ⟨hs,hhash⟩ := mem_filter.mp hs
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hs
    obtain ⟨i,hi,he⟩ := setAt_complete S (LayerCounts.mem_vertices.mp hS)
    have hcast : (code i : LocalField h) = (r : LocalField h) := by
      rw [hcode i hi,he]
      exact hhash
    have hci : code i = r := by
      have hv := congrArg ZMod.val hcast
      simpa only [ZMod.val_natCast_of_lt (hcodeLt i hi),ZMod.val_natCast_of_lt hr] using hv
    exact ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,hci⟩,congrArg shape he⟩

theorem left_count (w : Weight L (LocalField h)) {r : ℕ} (hr : r < localPrime h) :
    LightHistogram.count (leftCode w k) r (LocalMaskGraph.vertexCount L k) =
      HashFamily.bucketSize (LocalGraph.leftVertices L k) w (r : LocalField h) :=
  indexed_bucket_count w LocalGraph.leftWord LocalGraph.leftWord_injective
    (leftCode w k) (fun i _ => leftCode_lt w k i) (fun _ hi => leftCode_cast w hi) hr

theorem right_count (w : Weight L (LocalField h)) {r : ℕ} (hr : r < localPrime h) :
    LightHistogram.count (rightCode w k) r (LocalMaskGraph.vertexCount L k) =
      HashFamily.bucketSize (LocalGraph.rightVertices L k) w (r : LocalField h) :=
  indexed_bucket_count w LocalGraph.rightWord LocalGraph.rightWord_injective
    (rightCode w k) (fun i _ => rightCode_lt w k i) (fun _ hi => rightCode_cast w hi) hr

end ThreeSum.LocalMaskHashes
end

section
/-! unit: Submission.ThreeSum.LightTrimTest (from Submission/Submission/ThreeSum/LightTrimTest.lean) -/

/-! # The exact local retained-edge test -/

namespace ThreeSum.LightTrimTest

open Light

def flag (overlap leftCount rightCount cap : ℕ) : ℕ :=
  if overlap=0 ∧ leftCount≤cap ∧ rightCount≤cap then 1 else 0

theorem flag_le (overlap leftCount rightCount cap : ℕ) : flag overlap leftCount rightCount cap ≤ 1 := by
  unfold flag
  split <;> omega

theorem flag_eq_one (overlap leftCount rightCount cap : ℕ) :
    flag overlap leftCount rightCount cap=1 ↔ overlap=0 ∧ leftCount≤cap ∧ rightCount≤cap := by
  unfold flag
  split <;> simp_all

def body : Stmt :=
  .ite ((Cond.eq (v 0 ) ( k 0)))
    (.ite ((Cond.le (v 1 ) ( v 3)))
      (.ite ((Cond.le (v 2 ) ( v 3))) (.set 0 (k 1)) (.set 0 (k 0)))
      (.set 0 (k 0)))
    (.set 0 (k 0))

def time : ℕ := 30

variable {lim : Limits} {P : Program} {d : ℕ}

theorem meets {p x l r b : ℕ} (hp : P[p]? = some body) (μ : ℕ → ℤ)
    (hword : (1 : ℤ) ≤ lim.word) (hcap : ((b+1 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [x,l,r,b] μ time
      (fun v μ' => v=(flag x l r b : ℤ) ∧ μ'=μ) := by
  apply Meets.of_body hp
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.iteIffThen ((x : ℤ)=0) (fun hxZ => ?_) (fun hnxZ => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      all_goals repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
  · have hx : x=0 := by exact_mod_cast hxZ
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.iteIffThen ((l : ℤ)≤b) (fun hlZ => ?_) (fun hnlZ => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      all_goals repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
    · have hl : l≤b := by exact_mod_cast hlZ
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.iteIffThen ((r : ℤ)≤b) (fun hrZ => ?_) (fun hnrZ => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      all_goals repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      · have hr : r≤b := by exact_mod_cast hrZ
        (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen 1 ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
        exact ⟨by simp [flag,hx,hl,hr],rfl⟩
      · have hr : ¬r≤b := by exact_mod_cast hnrZ
        (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen 0 ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
        exact ⟨by simp [flag,hx,hl,hr],rfl⟩
    · have hl : ¬l≤b := by exact_mod_cast hnlZ
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen 0 ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      exact ⟨by simp [flag,hx,hl],rfl⟩
  · have hx : x≠0 := by exact_mod_cast hnxZ
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen 0 ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨by simp [flag,hx],rfl⟩

def program : Program := [body]

end ThreeSum.LightTrimTest
end

section
/-! unit: Submission.ThreeSum.LightPairFlags (from Submission/Submission/ThreeSum/LightPairFlags.lean) -/

/-!
# Constructing every candidate pair's key and trimming flag

All pairs of enumerated local vertices are visited. A zero coordinate-row
inner product tests disjointness; the two actual bucket counts determine
whether the pair survives. The local exhaustive scan is intentionally
unoptimized and its entire arithmetic and lookup cost is charged.
-/

namespace ThreeSum.LightPairFlags

open Light

set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

def pairKey (n p : ℕ) (left right : ℕ → ℕ) (i : ℕ) : ℕ :=
  left (i/n)*p+right (i%n)

def pairFlag (L n cap : ℕ) (bits : ℕ → ℕ → ℕ)
    (left right leftCount rightCount : ℕ → ℕ) (i : ℕ) : ℕ :=
  LightTrimTest.flag (LightBooleanDot.dot (bits (i/n)) (bits (i%n)) L)
    (leftCount (left (i/n))) (rightCount (right (i%n))) cap

def roundBody (pDivide pDot pTrim : ℕ) : Stmt :=
  (Stmt.seq (
  .call pDivide [v 11,v 6] 12 ) (Stmt.seq (
  .set 13 ((Expr.op Op.sub (v 11 ) ( (Expr.op Op.mul (v 12 ) ( v 6))))) ) (Stmt.seq (
  .call pDot [(Expr.op Op.add (v 0 ) ( (Expr.op Op.mul (v 12 ) ( v 7)))),(Expr.op Op.add (v 0 ) ( (Expr.op Op.mul (v 13 ) ( v 7)))),v 7] 14 ) (Stmt.seq (
  .set 15 (M ((Expr.op Op.add (v 1 ) ( v 12)))) ) (Stmt.seq (
  .set 16 (M ((Expr.op Op.add (v 2 ) ( v 13)))) ) (Stmt.seq (
  .call pTrim [v 14,M ((Expr.op Op.add (v 3 ) ( v 15))),M ((Expr.op Op.add (v 4 ) ( v 16))),v 9] 17 ) (Stmt.seq (
  .store ((Expr.op Op.add (v 5 ) ( v 11))) ((Expr.op Op.add ((Expr.op Op.mul (v 15 ) ( v 8)) ) ( v 16))) ) (
  .store ((Expr.op Op.add (v 10 ) ( v 11))) (v 17)
))))))))

def body (pDivide pDot pTrim : ℕ) : Stmt :=
  (Stmt.seq (
  .set 10 ((Expr.op Op.add (v 5 ) ( (Expr.op Op.mul (v 6 ) ( v 6))))) ) (
  .for 11 ((Expr.op Op.mul (v 6 ) ( v 6))) (roundBody pDivide pDot pTrim)
))

def roundTime (L n : ℕ) : ℕ := 20*n+LightBooleanDot.time L+LightTrimTest.time+350
def time (L n : ℕ) : ℕ := n*n*(roundTime L n+12)+30
def word (L n p cap : ℕ) : ℕ := 100*(n*n+p*p+cap+L+n+p+1)

def Inv (μ : ℕ → ℤ) (bits : ℕ → ℕ → ℕ) (left right leftCount rightCount : ℕ → ℕ)
    (bitPtr leftPtr rightPtr leftHist rightHist dst n L p cap i : ℕ) (σ : State) : Prop :=
  ∃ (a b c e f g : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame [bitPtr,leftPtr,rightPtr,leftHist,rightHist,dst,n,L,p,cap,dst+n*n,i,a,b,c,e,f,g],μ'⟩ ∧
    (∀ j < i, μ' (dst+j) = (pairKey n p left right j : ℤ)) ∧
    (∀ j < i, μ' (dst+n*n+j) = (pairFlag L n cap bits left right leftCount rightCount j : ℤ)) ∧
    SameOutside μ μ' dst (2*(n*n))

variable {lim : Limits} {P : Program} {d : ℕ}

theorem meets {pMain pDivide pDot pTrim : ℕ}
    (hmain : P[pMain]? = some (body pDivide pDot pTrim))
    (hdivide : P[pDivide]? = some LightSmallDivide.body)
    (hdot : P[pDot]? = some LightBooleanDot.body)
    (htrim : P[pTrim]? = some LightTrimTest.body)
    {μ : ℕ → ℤ} {bitPtr leftPtr rightPtr leftHist rightHist dst n L p cap : ℕ}
    (bits : ℕ → ℕ → ℕ) (left right leftCount rightCount : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d < lim.depth) (hn : 0 < n) (hp : 0 < p)
    (hbits : bitPtr+n*L ≤ dst) (hleft : leftPtr+n ≤ dst) (hright : rightPtr+n ≤ dst)
    (hleftHist : leftHist+p ≤ dst) (hrightHist : rightHist+p ≤ dst)
    (hspace : dst+2*(n*n) ≤ lim.space) (hword : (word L n p cap : ℤ) ≤ lim.word)
    (hbitsRead : ∀ i < n, ∀ j < L, μ (bitPtr+i*L+j) = (bits i j : ℤ))
    (hbitsValue : ∀ i < n, ∀ j < L, bits i j ≤ 1)
    (hleftRead : ∀ i < n, μ (leftPtr+i) = (left i : ℤ))
    (hrightRead : ∀ i < n, μ (rightPtr+i) = (right i : ℤ))
    (hleftLt : ∀ i < n, left i < p) (hrightLt : ∀ i < n, right i < p)
    (hleftCount : ∀ r < p, μ (leftHist+r) = (leftCount r : ℤ))
    (hrightCount : ∀ r < p, μ (rightHist+r) = (rightCount r : ℤ))
    (hleftBound : ∀ r < p, leftCount r ≤ n) (hrightBound : ∀ r < p, rightCount r ≤ n) :
    Meets lim P pMain d [bitPtr,leftPtr,rightPtr,leftHist,rightHist,dst,n,L,p,cap] μ (time L n)
      (fun _ μ' =>
        (∀ i < n*n, μ' (dst+i) = (pairKey n p left right i : ℤ)) ∧
        (∀ i < n*n, μ' (dst+n*n+i) = (pairFlag L n cap bits left right leftCount rightCount i : ℤ)) ∧
        SameOutside μ μ' dst (2*(n*n))) := by
  have hbudget (x : ℕ) (hx : x ≤ word L n p cap) : (x : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr hx).trans hword
  have hnWord := hbudget n (by unfold word; omega)
  have hpWord := hbudget p (by unfold word; omega)
  have hcapWord := hbudget cap (by unfold word; omega)
  have hLWord := hbudget L (by unfold word; omega)
  have heWord := hbudget (n*n) (by unfold word; omega)
  have h1Word := hbudget 1 (by unfold word; omega)
  have heWordZ : (n : ℤ)*(n : ℤ) ≤ lim.word := by exact_mod_cast heWord
  apply Meets.of_body hmain
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (dst+n*n : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, roundTime, word, ]; first | omega | (ring_nf; omega)) | omega | (simp [roundTime, word] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, roundTime, word] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine Ends.for (Inv μ bits left right leftCount rightCount
    bitPtr leftPtr rightPtr leftHist rightHist dst n L p cap) (n*n) (roundTime L n) ?_ ?_ ?_ ?_
    (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, roundTime, LightBooleanDot.time, LightTrimTest.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [roundTime, LightBooleanDot.time, LightTrimTest.time] <;> first | omega | (ring_nf; omega))))
  · refine ⟨0,0,0,0,0,0,μ,?_,?_,?_,SameOutside.refl⟩
    · exact congrArg (fun loc => (⟨loc,μ⟩ : State))
        ((update_frame_setLocal _ _ _).trans (frame_append_zeros _ 6).symm)
    · intro j hj; omega
    · intro j hj; omega
  · rintro i _ hi _ ⟨a,b,c,e,f,g,μ',rfl,writtenKeys,writtenFlags,kept⟩
    have hq : i/n < n := (Nat.div_lt_iff_lt_mul hn).mpr hi
    have hr : i%n < n := Nat.mod_lt i hn
    have hqmul : i/n*n ≤ i := Nat.div_mul_le_self i n
    have hqr : i%n+i/n*n = i := by simpa only [Nat.mul_comm] using Nat.mod_add_div i n
    have hdivWord : ((i+n+2 : ℕ) : ℤ) ≤ lim.word :=
      hbudget _ (by unfold word; omega)
    have hdivTime : LightSmallDivide.time i n ≤ 20*n+40 := by unfold LightSmallDivide.time; omega
    have hqWord := hbudget (i/n) (by unfold word; omega)
    have hrWord := hbudget (i%n) (by unfold word; omega)
    have hqNonneg : (0 : ℤ) ≤ (i : ℤ)/(n : ℤ) := by
      rw [← Int.natCast_ediv]
      exact Int.natCast_nonneg _
    have hrem : (i : ℤ)-((i/n : ℕ) : ℤ)*n = ((i%n : ℕ) : ℤ) := by exact_mod_cast (by omega : i-i/n*n=i%n)
    have hqmulZ : ((i/n : ℕ) : ℤ)*(n : ℤ) ≤ lim.word := by
      have hh : i/n*n ≤ word L n p cap := by unfold word; omega
      exact (by exact_mod_cast hh : ((i/n : ℕ) : ℤ)*(n : ℤ) ≤ (word L n p cap : ℤ)).trans hword
    have hqmulInt : (i : ℤ)/(n : ℤ)*n ≤ lim.word := by
      simpa only [Int.natCast_ediv] using hqmulZ
    have hqmulNonneg : (0 : ℤ) ≤ (i : ℤ)/(n : ℤ)*n := by
      rw [← Int.natCast_ediv,← Nat.cast_mul]
      exact Int.natCast_nonneg _
    have hremInt : (i : ℤ)-(i : ℤ)/(n : ℤ)*n = ((i%n : ℕ) : ℤ) := by
      simpa only [Int.natCast_ediv] using hrem
    unfold roundBody
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((LightSmallDivide.meets (d := d+1) (a := i) (b := n) hdivide μ' hdivWord) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (LightSmallDivide.meets (d := d+1) (a := i) (b := n) hdivide μ' hdivWord) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, roundTime, LightBooleanDot.time, LightTrimTest.time, LightSmallDivide.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [roundTime, LightBooleanDot.time, LightTrimTest.time, LightSmallDivide.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, roundTime, LightBooleanDot.time, LightTrimTest.time, LightSmallDivide.time] <;> omega)
      on_goal -1 => (rintro qval μ₁ ⟨hqval,hmem₁⟩; try with_unfolding_none refine Ends.skip ?_))
    subst μ₁
    subst qval
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (i%n : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hremInt, roundTime, LightBooleanDot.time, LightTrimTest.time, LightSmallDivide.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hremInt, roundTime, LightBooleanDot.time, LightTrimTest.time, LightSmallDivide.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hremInt, roundTime, LightBooleanDot.time, LightTrimTest.time, LightSmallDivide.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    have hqL : (i/n+1)*L ≤ n*L := Nat.mul_le_mul_right L (by omega)
    have hrL : (i%n+1)*L ≤ n*L := Nat.mul_le_mul_right L (by omega)
    have hqRow : bitPtr+i/n*L+L ≤ dst := by nlinarith
    have hrRow : bitPtr+i%n*L+L ≤ dst := by nlinarith
    have hqRead : ∀ j < L, μ' (bitPtr+i/n*L+j) = (bits (i/n) j : ℤ) := by
      intro j hj
      rw [kept _ (Or.inl (by omega))]
      exact hbitsRead _ hq j hj
    have hrRead : ∀ j < L, μ' (bitPtr+i%n*L+j) = (bits (i%n) j : ℤ) := by
      intro j hj
      rw [kept _ (Or.inl (by omega))]
      exact hbitsRead _ hr j hj
    have hqLMulWord : (((i/n)*L : ℕ) : ℤ) ≤ lim.word := by
      have hh : (i/n)*L ≤ lim.space := by omega
      exact (Int.ofNat_le.mpr hh).trans hw
    have hrLMulWord : (((i%n)*L : ℕ) : ℤ) ≤ lim.word := by
      have hh : (i%n)*L ≤ lim.space := by omega
      exact (Int.ofNat_le.mpr hh).trans hw
    have hqLInt : (i : ℤ)/(n : ℤ)*L ≤ lim.word := by
      simpa only [Nat.cast_mul,Int.natCast_ediv] using hqLMulWord
    have hqLNonneg : (0 : ℤ) ≤ (i : ℤ)/(n : ℤ)*L := by
      rw [← Int.natCast_ediv,← Nat.cast_mul]
      exact Int.natCast_nonneg _
    have hrLInt : (i : ℤ)%(n : ℤ)*L ≤ lim.word := by
      simpa only [Nat.cast_mul,Int.natCast_emod] using hrLMulWord
    have hrLNonneg : (0 : ℤ) ≤ (i : ℤ)%(n : ℤ)*L := by
      rw [← Int.natCast_emod,← Nat.cast_mul]
      exact Int.natCast_nonneg _
    have hqa : ((bitPtr : ℤ)+((i/n : ℕ) : ℤ)*L).toNat = bitPtr+i/n*L := by
      rw [← Nat.cast_mul,← Nat.cast_add,Int.toNat_natCast]
    have hra : ((bitPtr : ℤ)+((i%n : ℕ) : ℤ)*L).toNat = bitPtr+i%n*L := by
      rw [← Nat.cast_mul,← Nat.cast_add,Int.toNat_natCast]
    have hqaInt : ((bitPtr : ℤ)+(i : ℤ)/(n : ℤ)*L).toNat = bitPtr+i/n*L := by
      simpa only [Int.natCast_ediv] using hqa
    have hraInt : ((bitPtr : ℤ)+(i : ℤ)%(n : ℤ)*L).toNat = bitPtr+i%n*L := by
      simpa only [Int.natCast_emod] using hra
    have hqaBound : (bitPtr : ℤ)+(i : ℤ)/(n : ℤ)*L ≤ lim.word := by
      have hh : ((bitPtr+i/n*L : ℕ) : ℤ) ≤ lim.word := by
        exact (Int.ofNat_le.mpr (by omega : bitPtr+i/n*L ≤ lim.space)).trans hw
      simpa only [Nat.cast_add,Nat.cast_mul,Int.natCast_ediv] using hh
    have hraBound : (bitPtr : ℤ)+(i : ℤ)%(n : ℤ)*L ≤ lim.word := by
      have hh : ((bitPtr+i%n*L : ℕ) : ℤ) ≤ lim.word := by
        exact (Int.ofNat_le.mpr (by omega : bitPtr+i%n*L ≤ lim.space)).trans hw
      simpa only [Nat.cast_add,Nat.cast_mul,Int.natCast_emod] using hh
    have hdotCall := LightBooleanDot.meets (d := d+1) (μ := μ')
      (srcA := bitPtr+i/n*L) (srcB := bitPtr+i%n*L) (n := L)
      hdot (bits (i/n)) (bits (i%n)) hw (by omega) (by omega) hqRead hrRead
      (hbitsValue _ hq) (hbitsValue _ hr) h1Word
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hdotCall _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hdotCall ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hqa, hra, hqaInt, hraInt, roundTime, LightBooleanDot.time, LightTrimTest.time, LightSmallDivide.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hqa, hra, hqaInt, hraInt, roundTime, LightBooleanDot.time, LightTrimTest.time, LightSmallDivide.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hqa, hra, hqaInt, hraInt, roundTime, LightBooleanDot.time, LightTrimTest.time, LightSmallDivide.time] <;> omega)
      on_goal -1 => (rintro overlap μ₂ ⟨hoverlap,hmem₂⟩; try with_unfolding_none refine Ends.skip ?_))
    subst μ₂
    have hlr : μ' (leftPtr+i/n) = (left (i/n) : ℤ) :=
      (kept _ (Or.inl (by omega))).trans (hleftRead _ hq)
    have hrr : μ' (rightPtr+i%n) = (right (i%n) : ℤ) :=
      (kept _ (Or.inl (by omega))).trans (hrightRead _ hr)
    have hlLt := hleftLt _ hq
    have hrLt := hrightLt _ hr
    have hlAddr : ((leftPtr : ℤ)+(i : ℤ)/(n : ℤ)).toNat = leftPtr+i/n := by
      rw [← Int.natCast_ediv,← Nat.cast_add,Int.toNat_natCast]
    have hrAddr : ((rightPtr : ℤ)+(i : ℤ)%(n : ℤ)).toNat = rightPtr+i%n := by
      rw [← Int.natCast_emod,← Nat.cast_add,Int.toNat_natCast]
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (left (i/n) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hlAddr, hlr, roundTime, LightBooleanDot.time, LightTrimTest.time, LightSmallDivide.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hlAddr, hlr, roundTime, LightBooleanDot.time, LightTrimTest.time, LightSmallDivide.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hlAddr, hlr, roundTime, LightBooleanDot.time, LightTrimTest.time, LightSmallDivide.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (right (i%n) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hrAddr, hrr, roundTime, LightBooleanDot.time, LightTrimTest.time, LightSmallDivide.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hrAddr, hrr, roundTime, LightBooleanDot.time, LightTrimTest.time, LightSmallDivide.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hrAddr, hrr, roundTime, LightBooleanDot.time, LightTrimTest.time, LightSmallDivide.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    have hlc : μ' (leftHist+left (i/n)) = (leftCount (left (i/n)) : ℤ) :=
      (kept _ (Or.inl (by omega))).trans (hleftCount _ hlLt)
    have hrc : μ' (rightHist+right (i%n)) = (rightCount (right (i%n)) : ℤ) :=
      (kept _ (Or.inl (by omega))).trans (hrightCount _ hrLt)
    have hcL := hleftBound _ hlLt
    have hcR := hrightBound _ hrLt
    have ht := LightTrimTest.meets (d := d+1)
      (x := LightBooleanDot.dot (bits (i/n)) (bits (i%n)) L)
      (l := leftCount (left (i/n))) (r := rightCount (right (i%n))) (b := cap)
      htrim μ' h1Word (hbudget _ (by unfold word; omega))
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (ht _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen ht ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hoverlap, hlc, hrc, roundTime, LightBooleanDot.time, LightTrimTest.time, LightSmallDivide.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hoverlap, hlc, hrc, roundTime, LightBooleanDot.time, LightTrimTest.time, LightSmallDivide.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hoverlap, hlc, hrc, roundTime, LightBooleanDot.time, LightTrimTest.time, LightSmallDivide.time] <;> omega)
      on_goal -1 => (rintro flag μ₃ ⟨hflag,hmem₃⟩; try with_unfolding_none refine Ends.skip ?_))
    subst μ₃
    have hk : pairKey n p left right i < p*p := by
      unfold pairKey
      nlinarith
    have hkWord := hbudget (pairKey n p left right i) (by unfold word; omega)
    have hkWordZ : (left (i/n) : ℤ)*p+right (i%n) ≤ lim.word := by
      simpa only [pairKey,Nat.cast_add,Nat.cast_mul] using hkWord
    have hprodWord : ((left (i/n)*p : ℕ) : ℤ) ≤ lim.word := by
      have hh : left (i/n)*p ≤ word L n p cap := by unfold pairKey at hk; unfold word; omega
      exact (Int.ofNat_le.mpr hh).trans hword
    have hflag' : flag = (pairFlag L n cap bits left right leftCount rightCount i : ℤ) := hflag
    have hf : pairFlag L n cap bits left right leftCount rightCount i ≤ 1 := LightTrimTest.flag_le ..
    have hfZ : (pairFlag L n cap bits left right leftCount rightCount i : ℤ) ≤ lim.word := by omega
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (dst+i) (pairKey n p left right i : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pairKey, roundTime, LightBooleanDot.time, LightTrimTest.time, LightSmallDivide.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [pairKey, roundTime, LightBooleanDot.time, LightTrimTest.time, LightSmallDivide.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, pairKey, roundTime, LightBooleanDot.time, LightTrimTest.time, LightSmallDivide.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (dst+n*n+i) (pairFlag L n cap bits left right leftCount rightCount i : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hflag', roundTime, LightBooleanDot.time, LightTrimTest.time, LightSmallDivide.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hflag', roundTime, LightBooleanDot.time, LightTrimTest.time, LightSmallDivide.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hflag', roundTime, LightBooleanDot.time, LightTrimTest.time, LightSmallDivide.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨by simp,(i/n : ℕ),i%n,overlap,left (i/n),right (i%n),flag,
      Function.update (Function.update μ' (dst+i) (pairKey n p left right i : ℤ))
        (dst+n*n+i) (pairFlag L n cap bits left right leftCount rightCount i : ℤ),
      by simp [update_frame_setLocal],?_,?_,?_⟩
    · intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
        exact writtenKeys j hj
      · rw [Function.update_of_ne (by omega),Function.update_self]
    · intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
        exact writtenFlags j hj
      · rw [Function.update_self]
    · exact (kept.update ⟨by omega,by omega⟩ _).update ⟨by omega,by omega⟩ _
  · rintro _ _ ⟨a,b,c,e,f,g,μ',rfl,writtenKeys,writtenFlags,kept⟩
    exact ⟨writtenKeys,writtenFlags,kept⟩
  · rintro i _ _ _ ⟨a,b,c,e,f,g,μ',rfl,_,_,_⟩
    ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)

def program : Program := [body 1 2 3,LightSmallDivide.body,LightBooleanDot.body,LightTrimTest.body]

theorem program_meets
    {μ : ℕ → ℤ} {bitPtr leftPtr rightPtr leftHist rightHist dst n L p cap : ℕ}
    (bits : ℕ → ℕ → ℕ) (left right leftCount rightCount : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d < lim.depth) (hn : 0 < n) (hp : 0 < p)
    (hbits : bitPtr+n*L ≤ dst) (hleft : leftPtr+n ≤ dst) (hright : rightPtr+n ≤ dst)
    (hleftHist : leftHist+p ≤ dst) (hrightHist : rightHist+p ≤ dst)
    (hspace : dst+2*(n*n) ≤ lim.space) (hword : (word L n p cap : ℤ) ≤ lim.word)
    (hbitsRead : ∀ i < n, ∀ j < L, μ (bitPtr+i*L+j) = (bits i j : ℤ))
    (hbitsValue : ∀ i < n, ∀ j < L, bits i j ≤ 1)
    (hleftRead : ∀ i < n, μ (leftPtr+i) = (left i : ℤ))
    (hrightRead : ∀ i < n, μ (rightPtr+i) = (right i : ℤ))
    (hleftLt : ∀ i < n, left i < p) (hrightLt : ∀ i < n, right i < p)
    (hleftCount : ∀ r < p, μ (leftHist+r) = (leftCount r : ℤ))
    (hrightCount : ∀ r < p, μ (rightHist+r) = (rightCount r : ℤ))
    (hleftBound : ∀ r < p, leftCount r ≤ n) (hrightBound : ∀ r < p, rightCount r ≤ n) :
    Meets lim program 0 d [bitPtr,leftPtr,rightPtr,leftHist,rightHist,dst,n,L,p,cap] μ (time L n)
      (fun _ μ' =>
        (∀ i < n*n, μ' (dst+i) = (pairKey n p left right i : ℤ)) ∧
        (∀ i < n*n, μ' (dst+n*n+i) = (pairFlag L n cap bits left right leftCount rightCount i : ℤ)) ∧
        SameOutside μ μ' dst (2*(n*n))) :=
  meets rfl rfl rfl rfl bits left right leftCount rightCount hw hd hn hp
    hbits hleft hright hleftHist hrightHist hspace hword hbitsRead hbitsValue
    hleftRead hrightRead hleftLt hrightLt hleftCount hrightCount hleftBound hrightBound

theorem time_bound (L n : ℕ) : time L n ≤ 500*(n*n)*(L+n+1)+30 := by
  have hround : roundTime L n+12 ≤ 500*(L+n+1) := by
    unfold roundTime LightBooleanDot.time LightTrimTest.time
    omega
  have hmul := Nat.mul_le_mul_left (n*n) hround
  unfold time
  nlinarith

end ThreeSum.LightPairFlags
end

section
/-! unit: Submission.ThreeSum.LightSupportMark (from Submission/Submission/ThreeSum/LightSupportMark.lean) -/

/-!
# A Boolean support table with repeated keys

The routine clears the destination, then marks a key only when its validity
flag is one. Repeated retained representations set the same bit; this is
the support operation needed for a local hash-cover row.
-/

namespace ThreeSum.LightSupportMark

open Light Finset

def Hit (key valid : ℕ → ℕ) (r i : ℕ) : Prop :=
  ∃ j ∈ range i, valid j = 1 ∧ key j = r

instance (key valid : ℕ → ℕ) (r i : ℕ) : Decidable (Hit key valid r i) := by
  unfold Hit
  infer_instance

def bit (key valid : ℕ → ℕ) (r i : ℕ) : ℕ := if Hit key valid r i then 1 else 0

theorem bit_zero (key valid : ℕ → ℕ) (r : ℕ) : bit key valid r 0 = 0 := by
  simp [bit,Hit]

theorem hit_succ (key valid : ℕ → ℕ) (r i : ℕ) :
    Hit key valid r (i+1) ↔ Hit key valid r i ∨ (valid i=1 ∧ key i=r) := by
  simp only [Hit,mem_range]
  constructor
  · rintro ⟨j,hj,hv,hk⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact Or.inl ⟨j,hj,hv,hk⟩
    · exact Or.inr ⟨hv,hk⟩
  · rintro (⟨j,hj,hv,hk⟩ | ⟨hv,hk⟩)
    · exact ⟨j,by omega,hv,hk⟩
    · exact ⟨i,by omega,hv,hk⟩

theorem bit_succ_of_hit (key valid : ℕ → ℕ) (r i : ℕ)
    (hv : valid i=1) (hk : key i=r) : bit key valid r (i+1) = 1 :=
  if_pos ((hit_succ key valid r i).mpr (Or.inr ⟨hv,hk⟩))

theorem bit_succ_of_not (key valid : ℕ → ℕ) (r i : ℕ)
    (h : ¬(valid i=1 ∧ key i=r)) : bit key valid r (i+1) = bit key valid r i := by
  unfold bit
  by_cases hh : Hit key valid r i
  · have hn : Hit key valid r (i+1) := (hit_succ key valid r i).mpr (Or.inl hh)
    simp only [if_pos hh,if_pos hn]
  · have hn : ¬Hit key valid r (i+1) := by
      intro hi
      rcases (hit_succ key valid r i).mp hi with hi | hi
      · exact hh hi
      · exact h hi
    simp only [if_neg hh,if_neg hn]

def markBody : Stmt :=
  .for 5 (v 3) (
    .ite ((Cond.eq (M ((Expr.op Op.add (v 1 ) ( v 5))) ) ( k 1)))
      (.store ((Expr.op Op.add (v 2 ) ( M ((Expr.op Op.add (v 0 ) ( v 5)))))) (k 1)) .skip)

def markTime (n : ℕ) : ℕ := 40*n+6

variable {lim : Limits} {P : Program} {d : ℕ}

theorem mark_ends {μ : ℕ → ℤ} {loc : ℕ → ℤ} {keys flags dst n p : ℕ}
    (key valid : ℕ → ℕ)
    (hkeysLoc : loc 0=keys) (hflagsLoc : loc 1=flags) (hdstLoc : loc 2=dst) (hlen : loc 3=n)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hK : keys+n ≤ lim.space) (hF : flags+n ≤ lim.space) (hD : dst+p ≤ lim.space)
    (hsepK : Apart keys n dst p) (hsepF : Apart flags n dst p)
    (hkeys : ∀ i < n, μ (keys+i) = (key i : ℤ))
    (hflags : ∀ i < n, μ (flags+i) = (valid i : ℤ))
    (hkeyLt : ∀ i < n, key i < p)
    (hzero : ∀ r < p, μ (dst+r)=0) (hword : (1 : ℤ) ≤ lim.word) :
    Ends lim P d markBody ⟨loc,μ⟩ (markTime n)
      (fun σ' => (∀ r < p, σ'.mem (dst+r) = (bit key valid r n : ℤ)) ∧
        SameOutside μ σ'.mem dst p) := by
  let Inv := fun i (μ' : ℕ → ℤ) =>
    (∀ r < p, μ' (dst+r) = (bit key valid r i : ℤ)) ∧ SameOutside μ μ' dst p
  unfold markBody
  apply Ends.forMem Inv n 32 (hn := by omega) (hT := by unfold markTime; (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
  · exact ⟨by simpa only [bit_zero,Nat.cast_zero] using hzero,SameOutside.refl⟩
  · intro i μ' hi hI
    obtain ⟨hbits,hsame⟩ := hI
    have hk := hkeyLt i hi
    have hkr : μ' (keys+i) = (key i : ℤ) := (hsame _ (by omega)).trans (hkeys i hi)
    have hfr : μ' (flags+i) = (valid i : ℤ) := (hsame _ (by omega)).trans (hflags i hi)
    refine Ends.iteLast (fun hc => ?_) (fun hc => ?_)
      (by ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hflagsLoc, hfr] <;> omega))
    · have hv : valid i=1 := by simpa [hflagsLoc,hfr] using hc
      have ha : ((Expr.op Op.add (v 2 ) ( M ((Expr.op Op.add (v 0 ) ( v 5)))))).val ⟨Function.update loc 5 (i : ℤ),μ'⟩ =
          ((dst+key i : ℕ) : ℤ) := by ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hkeysLoc, hdstLoc, hkr] <;> omega)
      refine Ends.storeLast ?_ (by ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hkeysLoc, hdstLoc, hkr] <;> omega)) (by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
      change Function.update loc 5 (i : ℤ) = Function.update loc 5 (i : ℤ) ∧
        Inv (i+1) (Function.update μ' (((Expr.op Op.add (v 2 ) ( M ((Expr.op Op.add (v 0 ) ( v 5)))))).val
          ⟨Function.update loc 5 (i : ℤ),μ'⟩).toNat 1)
      rw [ha,Int.toNat_natCast]
      refine ⟨rfl,?_,hsame.update ⟨by omega,by omega⟩ 1⟩
      intro r hr
      by_cases he : key i=r
      · subst r
        rw [bit_succ_of_hit key valid (key i) i hv rfl]
        simp
      · rw [Function.update_of_ne (by omega),hbits r hr]
        rw [bit_succ_of_not key valid r i (by tauto)]
    · have hv : valid i≠1 := by simpa [hflagsLoc,hfr] using hc
      apply Ends.skip
      refine ⟨rfl,?_,hsame⟩
      intro r hr
      rw [bit_succ_of_not key valid r i (by tauto)]
      exact hbits r hr
  · intro μ' hI
    exact hI
  · intro i μ' hi hI
    simp [hlen]

def body (pFill : ℕ) : Stmt :=
  (Stmt.seq (
  .call pFill [v 2,v 4,k 0] 6 ) ( markBody
))

def time (n p : ℕ) : ℕ := fillTime p+markTime n+10

theorem meets {pMain pFill : ℕ}
    (hmain : P[pMain]? = some (body pFill)) (hfill : P[pFill]? = some fillBody)
    {μ : ℕ → ℤ} {keys flags dst n p : ℕ}
    (key valid : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d < lim.depth)
    (hK : keys+n ≤ lim.space) (hF : flags+n ≤ lim.space) (hD : dst+p ≤ lim.space)
    (hsepK : Apart keys n dst p) (hsepF : Apart flags n dst p)
    (hkeys : ∀ i < n, μ (keys+i) = (key i : ℤ))
    (hflags : ∀ i < n, μ (flags+i) = (valid i : ℤ))
    (hkeyLt : ∀ i < n, key i < p) (hword : (1 : ℤ) ≤ lim.word) :
    Meets lim P pMain d [keys,flags,dst,n,p] μ (time n p)
      (fun _ μ' => (∀ r < p, μ' (dst+r) = (bit key valid r n : ℤ)) ∧
        SameOutside μ μ' dst p) := by
  apply Meets.of_body hmain
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((fill_meets (d := d+1) (μ := μ) (dst := dst) (n := p) (x := 0) hfill hw hD) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (fill_meets (d := d+1) (μ := μ) (dst := dst) (n := p) (x := 0) hfill hw hD) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, markTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [markTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, markTime] <;> omega)
      on_goal -1 => (rintro v μ₁ ⟨hfilled,hkept⟩; try with_unfolding_none refine Ends.skip ?_))
  have hkr : ∀ i < n, μ₁ (keys+i) = (key i : ℤ) := by
    intro i hi
    exact (hkept _ (by omega)).trans (hkeys i hi)
  have hfr : ∀ i < n, μ₁ (flags+i) = (valid i : ℤ) := by
    intro i hi
    exact (hkept _ (by omega)).trans (hflags i hi)
  have hzero : ∀ r < p, μ₁ (dst+r)=0 := by
    intro r hr
    exact (hfilled r (by simpa using hr)).trans (List.getElem_replicate ..)
  apply Ends.pieceLast (mark_ends key valid (by simp) (by simp) (by simp) (by simp)
    hw hK hF hD hsepK hsepF hkr hfr hkeyLt hzero hword)
  · intro σ' hpost
    exact ⟨hpost.1,fun a ha => (hpost.2 a ha).trans (hkept a ha)⟩

def program : Program := [body 1,fillBody]

end ThreeSum.LightSupportMark
end

section
/-! unit: Submission.ThreeSum.LocalCoverMatrix (from Submission/Submission/ThreeSum/LocalCoverMatrix.lean) -/

/-!
# The literal cover-matrix entry is the retained-edge predicate

This identifies the actual all-pairs, histogram-trimmed support table with
the same `Covers` relation used by the finite moment and greedy proof.
-/

namespace ThreeSum.LocalCoverMatrix

open Finset LocalHashMoments LocalCoverBounds LocalMaskGraph LocalMaskHashes

variable {h L k : ℕ}

def bits (L k i : ℕ) : ℕ → ℕ := LightMaskBits.bit L (maskAt L k i)
def leftCount (w : Weight L (LocalField h)) (k : ℕ) : ℕ → ℕ :=
  fun r => LightHistogram.count (leftCode w k) r (LocalMaskGraph.vertexCount L k)
def rightCount (w : Weight L (LocalField h)) (k : ℕ) : ℕ → ℕ :=
  fun r => LightHistogram.count (rightCode w k) r (LocalMaskGraph.vertexCount L k)
def key (w : Weight L (LocalField h)) (k : ℕ) : ℕ → ℕ :=
  LightPairFlags.pairKey (LocalMaskGraph.vertexCount L k) (localPrime h)
    (leftCode w k) (rightCode w k)
def valid (w : Weight L (LocalField h)) (k B : ℕ) : ℕ → ℕ :=
  LightPairFlags.pairFlag L (LocalMaskGraph.vertexCount L k) B (bits L k)
    (leftCode w k) (rightCode w k) (leftCount w k) (rightCount w k)
def entry (w : Weight L (LocalField h)) (k B r : ℕ) : ℕ :=
  LightSupportMark.bit (key w k) (valid w k B) r
    (LocalMaskGraph.vertexCount L k*LocalMaskGraph.vertexCount L k)

theorem entry_le (w : Weight L (LocalField h)) (k B r : ℕ) : entry w k B r ≤ 1 := by
  unfold entry LightSupportMark.bit
  split <;> omega

theorem radix_div {p a b : ℕ} (hb : b < p) : (a*p+b)/p=a := by
  rw [Nat.add_comm,Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt hb]
  omega

theorem radix_mod {p a b : ℕ} (hb : b < p) : (a*p+b)%p=b := by
  rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hb]

theorem radix_injective {p a b c e : ℕ} (hb : b < p) (he : e < p)
    (hh : a*p+b=c*p+e) : a=c ∧ b=e := by
  exact ⟨by simpa only [radix_div hb,radix_div he] using congrArg (fun j => j/p) hh,
    by simpa only [radix_mod hb,radix_mod he] using congrArg (fun j => j%p) hh⟩

theorem covers_iff_edge (w : Weight L (LocalField h)) (k B : ℕ)
    (a b : LocalField h) :
    Covers L k B w (a,b) ↔ ∃ e : LocalGraph.Edge L k,
      HashFamily.hashValue w (LocalGraph.left e)=a ∧
      HashFamily.hashValue w (LocalGraph.right e)=b ∧
      HashFamily.bucketSize (LocalGraph.leftVertices L k) w a ≤ B ∧
      HashFamily.bucketSize (LocalGraph.rightVertices L k) w b ≤ B := by
  constructor
  · exact cover_has_edge
  · rintro ⟨e,ha,hb,hleft,hright⟩
    apply Nat.ne_of_gt
    apply Finset.card_pos.mpr
    refine ⟨e,?_⟩
    simp only [HashFamily.trimmedPairEvent,
      HashFamily.pairEvent,mem_filter,mem_univ,true_and]
    exact ⟨⟨ha,hb⟩,hleft,hright⟩

theorem valid_iff (w : Weight L (LocalField h)) {B i : ℕ}
    (hi : i < LocalMaskGraph.vertexCount L k*LocalMaskGraph.vertexCount L k) :
    valid w k B i=1 ↔
      Disjoint (setAt L k (i/LocalMaskGraph.vertexCount L k))
        (setAt L k (i%LocalMaskGraph.vertexCount L k)) ∧
      leftCount w k (leftCode w k (i/LocalMaskGraph.vertexCount L k)) ≤ B ∧
      rightCount w k (rightCode w k (i%LocalMaskGraph.vertexCount L k)) ≤ B := by
  have hn : 0 < LocalMaskGraph.vertexCount L k := by nlinarith
  have hq : i/LocalMaskGraph.vertexCount L k < LocalMaskGraph.vertexCount L k :=
    (Nat.div_lt_iff_lt_mul hn).mpr hi
  have hr := Nat.mod_lt i hn
  unfold valid LightPairFlags.pairFlag bits
  rw [LightTrimTest.flag_eq_one,indexed_dot_zero_iff hq hr]

theorem entry_eq_one_iff (w : Weight L (LocalField h)) {B a b : ℕ}
    (ha : a < localPrime h) (hb : b < localPrime h) :
    entry w k B (a*localPrime h+b)=1 ↔
      Covers L k B w ((a : LocalField h),(b : LocalField h)) := by
  have hbit : entry w k B (a*localPrime h+b)=1 ↔
      LightSupportMark.Hit (key w k) (valid w k B) (a*localPrime h+b)
        (LocalMaskGraph.vertexCount L k*LocalMaskGraph.vertexCount L k) := by
    unfold entry LightSupportMark.bit
    split <;> simp_all
  rw [hbit,covers_iff_edge]
  constructor
  · rintro ⟨i,hi,hvalid,hkey⟩
    have hi' := mem_range.mp hi
    have hn : 0 < LocalMaskGraph.vertexCount L k := by nlinarith
    have hq : i/LocalMaskGraph.vertexCount L k < LocalMaskGraph.vertexCount L k :=
      (Nat.div_lt_iff_lt_mul hn).mpr hi'
    have hr := Nat.mod_lt i hn
    obtain ⟨hdisj,hleft,hright⟩ := (valid_iff w hi').mp hvalid
    obtain ⟨hca,hcb⟩ := radix_injective (rightCode_lt w k _) hb hkey
    let e : LocalGraph.Edge L k :=
      ⟨(setAt L k (i/LocalMaskGraph.vertexCount L k),
        setAt L k (i%LocalMaskGraph.vertexCount L k)),
        LayerCounts.mem_edgeSet.mpr ⟨setAt_card hq,setAt_card hr,hdisj⟩⟩
    refine ⟨e,?_,?_,?_,?_⟩
    · exact (leftCode_cast w hq).symm.trans (congrArg (fun n : ℕ => (n : LocalField h)) hca)
    · exact (rightCode_cast w hr).symm.trans (congrArg (fun n : ℕ => (n : LocalField h)) hcb)
    · change LightHistogram.count _ _ _ ≤ B at hleft
      rw [hca,left_count w ha] at hleft
      exact hleft
    · change LightHistogram.count _ _ _ ≤ B at hright
      rw [hcb,right_count w hb] at hright
      exact hright
  · rintro ⟨e,hleftHash,hrightHash,hleft,hright⟩
    obtain ⟨i,hi,hei⟩ := setAt_complete e.val.1 (LocalGraph.edge_data e).1
    obtain ⟨j,hj,hej⟩ := setAt_complete e.val.2 (LocalGraph.edge_data e).2.1
    have hn : 0 < LocalMaskGraph.vertexCount L k := by omega
    have hidx : i*LocalMaskGraph.vertexCount L k+j <
        LocalMaskGraph.vertexCount L k*LocalMaskGraph.vertexCount L k := by nlinarith
    have hq := radix_div hj (a := i)
    have hr := radix_mod hj (a := i)
    have hca : leftCode w k i=a := by
      rw [leftCode_val w hi,hei]
      change (HashFamily.hashValue w (LocalGraph.left e)).val=a
      rw [hleftHash,ZMod.val_natCast_of_lt ha]
    have hcb : rightCode w k j=b := by
      rw [rightCode_val w hj,hej]
      change (HashFamily.hashValue w (LocalGraph.right e)).val=b
      rw [hrightHash,ZMod.val_natCast_of_lt hb]
    refine ⟨i*LocalMaskGraph.vertexCount L k+j,mem_range.mpr hidx,?_,?_⟩
    · rw [valid_iff w hidx,hq,hr,hei,hej,hca,hcb]
      refine ⟨(LocalGraph.edge_data e).2.2,?_,?_⟩
      · simpa only [leftCount,left_count w ha] using hleft
      · simpa only [rightCount,right_count w hb] using hright
    · unfold key LightPairFlags.pairKey
      rw [hq,hr,hca,hcb]

end ThreeSum.LocalCoverMatrix
end

section
/-! unit: Submission.ThreeSum.WeightEnumeration (from Submission/Submission/ThreeSum/WeightEnumeration.lean) -/

/-!
# Ordered radix enumeration of local hash coefficients

The Cartesian-product list used by `allWeights` enumerates the first
coordinate most slowly. The radix index consequently stores that coordinate
in its most significant digit. The equality below is equality of lists,
including their order and repetitions, rather than a membership equivalence.
-/

namespace ThreeSum.WeightEnumeration

open LocalHashMoments

variable {ι K : Type*} [DecidableEq ι] [NatCast K]

/-- Flattening consecutive fixed-width blocks gives the ordinary range. -/
theorem range_blocks (m q : ℕ) :
    (List.range m).flatMap (fun b => (List.range q).map (fun r => b*q+r)) =
      List.range (m*q) := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [List.range_succ,List.flatMap_append,List.flatMap_singleton,ih,Nat.succ_mul]
    exact List.range_add.symm

/-- A dependent-list decoder matching `List.pi` exactly. The remaining
digits are decoded after removing the current most significant digit. -/
def decode (p : ℕ) : (l : List ι) → ℕ → (∀ i, i ∈ l → K)
  | [], _ => List.Pi.nil (fun _ => K)
  | i::l, k => List.Pi.cons i l ((k/p^l.length%p : ℕ) : K) (decode p l (k%p^l.length))

theorem pi_eq_range (p : ℕ) (l : List ι) :
    List.pi l (fun _ => (List.range p).map (fun n : ℕ => (n : K))) =
      (List.range (p^l.length)).map (decode (K := K) p l) := by
  induction l with
  | nil => simp [decode]
  | cons i l ih =>
    rw [List.pi_cons,ih]
    simp only [List.flatMap_map,List.map_map,List.length_cons,pow_succ',← range_blocks,
      List.map_flatMap]
    apply List.flatMap_congr
    intro b hb
    have hbp : b < p := List.mem_range.mp hb
    apply List.map_congr_left
    intro r hr
    have hrq : r < p^l.length := List.mem_range.mp hr
    have hq : 0 < p^l.length := by omega
    have hdiv : (b*p^l.length+r)/p^l.length = b := by
      rw [Nat.add_comm,Nat.add_mul_div_right _ _ hq,Nat.div_eq_of_lt hrq]
      simp
    simp only [Function.comp_apply,decode,hdiv,Nat.mod_eq_of_lt hbp,
      Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hrq]

theorem low_digit (p n e t : ℕ) (he : e < t) :
    (n%p^t)/p^e%p = n/p^e%p := by
  have hpow : p^t = p^e*p^(t-e) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow,Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega : t-e ≠ 0))]

/-- Each coordinate is the digit at its first occurrence in the list. -/
theorem decode_eq_digit (p : ℕ) (l : List ι) (k : ℕ) (i : ι) (hi : i ∈ l) :
    decode (K := K) p l k i hi = ((k/p^(l.length-1-l.idxOf i)%p : ℕ) : K) := by
  induction l generalizing k i with
  | nil => simp at hi
  | cons a l ih =>
    by_cases hia : i = a
    · subst i
      simp [decode,List.Pi.cons_def]
    · have hil : i ∈ l := (List.mem_cons.mp hi).resolve_left hia
      have hidx : l.idxOf i < l.length := List.idxOf_lt_length_of_mem hil
      simp only [decode,List.Pi.cons_def,dif_neg hia]
      rw [ih (k%p^l.length) i hil,List.idxOf_cons_ne _ (Ne.symm hia)]
      simp only [List.length_cons,Nat.succ_sub_one]
      rw [show l.length-(l.idxOf i+1) = l.length-1-l.idxOf i by omega]
      exact congrArg (fun n : ℕ => (n : K)) (low_digit p k _ _ (by omega))

def liftCoordinate {L : ℕ} (i : Fin L × Bool) : Fin (L+1) × Bool := (i.1.succ,i.2)

theorem liftCoordinate_injective (L : ℕ) :
    Function.Injective (@liftCoordinate L) := by
  intro i j hij
  apply Prod.ext
  · exact Fin.succ_injective L (congrArg Prod.fst hij)
  · exact congrArg (fun z : Fin (L+1) × Bool => z.2) hij

theorem coordinates_succ (L : ℕ) :
    coordinates (L+1) = (0,false)::(0,true)::(coordinates L).map liftCoordinate := by
  simp only [coordinates,List.finRange_succ,List.flatMap_cons,List.flatMap_map,
    List.map_flatMap,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
    liftCoordinate]

theorem coordinates_length (L : ℕ) : (coordinates L).length = 2*L := by
  induction L with
  | zero => simp [coordinates]
  | succ L ih =>
    rw [coordinates_succ]
    simp only [List.length_cons,List.length_map,ih]
    omega

theorem idxOf_map_injective {κ : Type*} [DecidableEq κ] (f : ι → κ)
    (hf : Function.Injective f) (l : List ι) (x : ι) :
    (l.map f).idxOf (f x) = l.idxOf x := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.idxOf_cons,hf.beq_eq,ih]

/-- The list order is `(0,false),(0,true),(1,false),(1,true),...`. -/
def coordinateIndex {L : ℕ} (i : Fin L × Bool) : ℕ :=
  2*i.1.val+(if i.2 then 1 else 0)

theorem coordinates_idxOf {L : ℕ} (i : Fin L × Bool) :
    (coordinates L).idxOf i = coordinateIndex i := by
  rcases i with ⟨i,b⟩
  induction L with
  | zero => exact Fin.elim0 i
  | succ L ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · cases b <;> simp [coordinates_succ,coordinateIndex]
    · have hmap : ((coordinates L).map liftCoordinate).idxOf (j.succ,b) =
          (coordinates L).idxOf (j,b) := by
        change ((coordinates L).map liftCoordinate).idxOf (liftCoordinate (j,b)) = _
        simp only [List.idxOf,List.findIdx_map,Function.comp_def,
          (liftCoordinate_injective L).beq_eq]
      have hne : (0 : Fin (L+1)) ≠ j.succ := by
        intro he
        have hh := congrArg Fin.val he
        simp only [Fin.val_zero,Fin.val_succ] at hh
        omega
      rw [coordinates_succ]
      simp only [List.idxOf_cons,cond_eq_ite,beq_iff_eq,Prod.mk.injEq,hne,false_and,
        ite_false,hmap,ih j]
      unfold coordinateIndex
      simp only [Fin.val_succ]
      omega

theorem coordinateIndex_lt {L : ℕ} (i : Fin L × Bool) : coordinateIndex i < 2*L := by
  have hi := i.1.isLt
  unfold coordinateIndex
  split <;> omega

def digit (p width k coordinate : ℕ) : ℕ := k/p^(width-1-coordinate)%p

/-- The coefficient function obtained from one ordinary range index. -/
def decodedWeight (L p k : ℕ) : Weight L K :=
  fun i => (digit p (2*L) k (coordinateIndex i) : K)

/-- Exact ordered equality, preserving the occurrence indices used by the
greedy schedule and global hash encoding. -/
theorem allWeights_eq_range (L p : ℕ) :
    allWeights L ((List.range p).map (fun n : ℕ => (n : K))) =
      (List.range (p^(2*L))).map (decodedWeight (K := K) L p) := by
  unfold allWeights
  rw [pi_eq_range,List.map_map,coordinates_length]
  apply List.map_congr_left
  intro k hk
  funext i
  have hidx := coordinates_idxOf i
  simp only [List.idxOf,Bool.beq_eq_decide_eq] at hidx
  simp only [Function.comp_apply,decode_eq_digit,coordinates_length,
    decodedWeight,digit,List.idxOf,Bool.beq_eq_decide_eq,hidx]

theorem allWeights_length (L p : ℕ) :
    (allWeights L ((List.range p).map (fun n : ℕ => (n : K)))).length = p^(2*L) := by
  rw [allWeights_eq_range,List.length_map,List.length_range]

theorem digit_lt {p width k coordinate : ℕ} (hp : 0 < p) : digit p width k coordinate < p :=
  Nat.mod_lt _ hp

theorem decodedWeight_val (L p k : ℕ) (i : Fin L × Bool) :
    (decodedWeight (K := ZMod p) L p k i).val = digit p (2*L) k (coordinateIndex i) := by
  simp [decodedWeight,digit,ZMod.val_natCast]

theorem getElem_allWeights (L p k : ℕ) (hk : k < p^(2*L)) :
    (allWeights L ((List.range p).map (fun n : ℕ => (n : K))))[k]'(by
      rw [allWeights_length]; exact hk) = decodedWeight (K := K) L p k := by
  simp only [allWeights_eq_range,List.getElem_map,List.getElem_range]

theorem getD_allWeights (L p k : ℕ) (fallback : Weight L K) (hk : k < p^(2*L)) :
    (allWeights L ((List.range p).map (fun n : ℕ => (n : K)))).getD k fallback =
      decodedWeight (K := K) L p k := by
  rw [List.getD_eq_getElem _ _ (by rw [allWeights_length]; exact hk)]
  exact getElem_allWeights L p k hk

theorem localWeights_eq_range (h : ℕ) :
    allWeights (512*h) (localValues h) =
      (List.range ((LocalCoverBounds.localPrime h)^(2*(512*h)))).map
        (decodedWeight (K := LocalField h) (512*h) (LocalCoverBounds.localPrime h)) := by
  exact allWeights_eq_range _ _

/-- Rewriting the schedule preserves its precise tie rule and every chosen
map occurrence because the candidate lists are equal in order. -/
theorem localSchedule_eq_radix (h : ℕ) :
    localSchedule h =
      Cover.greedyChoices
        ((List.range ((LocalCoverBounds.localPrime h)^(2*(512*h)))).map
          (decodedWeight (K := LocalField h) (512*h) (LocalCoverBounds.localPrime h)))
        (Covers (512*h) h (bucketBound (512*h) h (Fintype.card (LocalField h))))
        (Finset.univ : Finset (LocalField h × LocalField h))
        (scheduleLength h (Fintype.card (LocalField h))) := by
  unfold localSchedule schedule
  rw [localWeights_eq_range]

end ThreeSum.WeightEnumeration
end

section
/-! unit: Submission.ThreeSum.LightCoverSelect (from Submission/Submission/ThreeSum/LightCoverSelect.lean) -/

/-! # Actual first-maximum candidate selection from a Boolean cover matrix -/

namespace ThreeSum.LightCoverSelect

open Light

def body (pScores pMinimum : ℕ) : Stmt :=
  (Stmt.seq (
  .call pScores [v 0,v 1,v 2,v 4,v 3] 5 ) (
  .call pMinimum [v 2,v 3] 0
))

def time (rows cols : ℕ) : ℕ :=
  LightCoverScores.time rows cols+LightMinimum.time rows+60

variable {lim : Limits} {P : Program} {d : ℕ}

theorem meets {pMain pScores pDot pMinimum : ℕ}
    (hmain : P[pMain]? = some (body pScores pMinimum))
    (hscores : P[pScores]? = some (LightCoverScores.body pDot))
    (hdot : P[pDot]? = some LightBooleanDot.body)
    (hminimum : P[pMinimum]? = some LightMinimum.body)
    {μ : ℕ → ℤ} {src activePtr work rows cols : ℕ}
    (matrix : ℕ → ℕ → ℕ) (active : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+1 < lim.depth)
    (hrows : 0 < rows)
    (hsrc : src+rows*cols ≤ work) (hactive : activePtr+cols ≤ work)
    (hspace : work+rows ≤ lim.space)
    (hread : ∀ i < rows, ∀ j < cols, μ (src+i*cols+j) = (matrix i j : ℤ))
    (hreadActive : ∀ j < cols, μ (activePtr+j) = (active j : ℤ))
    (hmatrix : ∀ i < rows, ∀ j < cols, matrix i j ≤ 1)
    (hactiveValue : ∀ j < cols, active j ≤ 1)
    (hword : (1 : ℤ) ≤ lim.word) :
    Meets lim P pMain d [src,activePtr,work,rows,cols] μ (time rows cols)
      (fun r μ' =>
        r = (LightMinimum.least (fun i => -(LightCoverScores.score matrix active cols i : ℤ)) rows : ℤ) ∧
        SameOutside μ μ' work rows) := by
  apply Meets.of_body hmain
  unfold body time
  have hc := LightCoverScores.meets (d := d+1) (μ := μ)
    (src := src) (activePtr := activePtr) (dst := work) (rows := rows) (cols := cols)
    hscores hdot matrix active hw hd hsrc hactive hspace hread hreadActive hmatrix hactiveValue hword
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hc ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightCoverScores.time, LightBooleanDot.time, LightMinimum.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightCoverScores.time, LightBooleanDot.time, LightMinimum.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightCoverScores.time, LightBooleanDot.time, LightMinimum.time] <;> omega)
      on_goal -1 => (rintro v μ₁ ⟨written,kept⟩; try with_unfolding_none refine Ends.skip ?_))
  have hm := LightMinimum.meets (d := d+1) (μ := μ₁) (src := work) (n := rows)
    hminimum (fun i => -(LightCoverScores.score matrix active cols i : ℤ))
    hw hrows hspace written
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hm _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hm ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightCoverScores.time, LightBooleanDot.time, LightMinimum.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightCoverScores.time, LightBooleanDot.time, LightMinimum.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightCoverScores.time, LightBooleanDot.time, LightMinimum.time] <;> omega)
      on_goal -1 => (rintro r μ₂ ⟨hr,hmem⟩; try with_unfolding_none refine Ends.skip ?_))
  subst μ₂
  exact ⟨hr,kept⟩

structure Procs (P : Program) (pMain : ℕ) where
  pScores : ℕ
  pDot : ℕ
  pMinimum : ℕ
  main : P[pMain]? = some (body pScores pMinimum)
  scores : P[pScores]? = some (LightCoverScores.body pDot)
  dot : P[pDot]? = some LightBooleanDot.body
  minimum : P[pMinimum]? = some LightMinimum.body

theorem Procs.meets {pMain : ℕ} (S : Procs P pMain)
    {μ : ℕ → ℤ} {src activePtr work rows cols : ℕ}
    (matrix : ℕ → ℕ → ℕ) (active : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+1 < lim.depth)
    (hrows : 0 < rows)
    (hsrc : src+rows*cols ≤ work) (hactive : activePtr+cols ≤ work)
    (hspace : work+rows ≤ lim.space)
    (hread : ∀ i < rows, ∀ j < cols, μ (src+i*cols+j) = (matrix i j : ℤ))
    (hreadActive : ∀ j < cols, μ (activePtr+j) = (active j : ℤ))
    (hmatrix : ∀ i < rows, ∀ j < cols, matrix i j ≤ 1)
    (hactiveValue : ∀ j < cols, active j ≤ 1)
    (hword : (1 : ℤ) ≤ lim.word) :
    Meets lim P pMain d [src,activePtr,work,rows,cols] μ (time rows cols)
      (fun r μ' =>
        r = (LightMinimum.least (fun i => -(LightCoverScores.score matrix active cols i : ℤ)) rows : ℤ) ∧
        SameOutside μ μ' work rows) :=
  LightCoverSelect.meets S.main S.scores S.dot S.minimum matrix active hw hd hrows
    hsrc hactive hspace hread hreadActive hmatrix hactiveValue hword

def program : Program :=
  [body 1 3,LightCoverScores.body 2,LightBooleanDot.body,LightMinimum.body]

theorem program_meets
    {μ : ℕ → ℤ} {src activePtr work rows cols : ℕ}
    (matrix : ℕ → ℕ → ℕ) (active : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+1 < lim.depth)
    (hrows : 0 < rows)
    (hsrc : src+rows*cols ≤ work) (hactive : activePtr+cols ≤ work)
    (hspace : work+rows ≤ lim.space)
    (hread : ∀ i < rows, ∀ j < cols, μ (src+i*cols+j) = (matrix i j : ℤ))
    (hreadActive : ∀ j < cols, μ (activePtr+j) = (active j : ℤ))
    (hmatrix : ∀ i < rows, ∀ j < cols, matrix i j ≤ 1)
    (hactiveValue : ∀ j < cols, active j ≤ 1)
    (hword : (1 : ℤ) ≤ lim.word) :
    Meets lim program 0 d [src,activePtr,work,rows,cols] μ (time rows cols)
      (fun r μ' =>
        r = (LightMinimum.least (fun i => -(LightCoverScores.score matrix active cols i : ℤ)) rows : ℤ) ∧
        SameOutside μ μ' work rows) :=
  meets rfl rfl rfl rfl matrix active hw hd hrows hsrc hactive hspace hread hreadActive
    hmatrix hactiveValue hword

end ThreeSum.LightCoverSelect
end

section
/-! unit: Submission.ThreeSum.LightCoverUpdate (from Submission/Submission/ThreeSum/LightCoverUpdate.lean) -/

/-! # Removing the targets covered by the selected candidate -/

namespace ThreeSum.LightCoverUpdate

open Light

def body : Stmt :=
  pass 3 (v 2) (v 1)
    ((Expr.op Op.mul (M ((Expr.op Op.add (v 1 ) ( v 3))) ) ( ((Expr.op Op.sub (k 1 ) ( M ((Expr.op Op.add (v 0 ) ( v 3)))))))))

def time (n : ℕ) : ℕ := 26*n+6

variable {lim : Limits} {P : Program} {d : ℕ}

theorem meets {p : ℕ} (hp : P[p]? = some body)
    {μ : ℕ → ℤ} {row activePtr n : ℕ} (cover active : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hrow : row+n ≤ lim.space) (hactive : activePtr+n ≤ lim.space)
    (hsep : Apart row n activePtr n)
    (hread : ∀ j < n, μ (row+j) = (cover j : ℤ))
    (hreadActive : ∀ j < n, μ (activePtr+j) = (active j : ℤ))
    (hcover : ∀ j < n, cover j ≤ 1) (hact : ∀ j < n, active j ≤ 1)
    (hword : (1 : ℤ) ≤ lim.word) :
    Meets lim P p d [row,activePtr,n] μ (time n)
      (fun _ μ' => (∀ j < n, μ' (activePtr+j) = ((active j*(1-cover j) : ℕ) : ℤ)) ∧
        SameOutside μ μ' activePtr n) := by
  have he (j : ℕ) (hj : j < n) :
      ((active j*(1-cover j) : ℕ) : ℤ) = (active j : ℤ)*(1-(cover j : ℤ)) := by
    rw [Nat.cast_mul,Nat.cast_sub (hcover j hj)]
    norm_num
  refine Meets.of_body hp (Ends.pass
    (fun j => (active j : ℤ)*(1-(cover j : ℤ))) (fun j hj => ?_)
    ⟨fun j hj => (wrote_done (μ := μ) (dst := activePtr)
      (f := fun j => (active j : ℤ)*(1-(cover j : ℤ))) hj).trans (he j hj).symm,by ((try refine SameOn.cell ?_) <;> intro x hx <;> (first | ((repeat ((with_reducible rename SameOn _ _ _ => h); (try have := h x (by omega)); revert h)) <;> intros <;> simp only [Function.update_apply, wrote] at *; omega) | (simp [] at hx; (repeat ((with_reducible rename SameOn _ _ _ => h); (try have := h x (by omega)); revert h)) <;> intros <;> simp only [Function.update_apply, wrote] at *; omega) | ((repeat ((with_reducible rename SameOn _ _ _ => h); (try have := h x (by omega)); revert h)) <;> intros <;> simp only [Function.update_apply, wrote] at *; fail "The cell x may have changed.")))⟩ hw hactive rfl rfl
    (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time, ]; first | omega | (ring_nf; omega)) | omega | (simp [time] <;> first | omega | (ring_nf; omega)))))
  have hr : wrote μ activePtr (fun j => (active j : ℤ)*(1-(cover j : ℤ))) j (row+j) = μ (row+j) :=
    wrote_rest (by omega)
  have ha : wrote μ activePtr (fun j => (active j : ℤ)*(1-(cover j : ℤ))) j (activePtr+j) = μ (activePtr+j) :=
    wrote_rest (by omega)
  have hrc := hread j hj
  have hac := hreadActive j hj
  have hc := hcover j hj
  have hav := hact j hj
  have hcZ : (0 : ℤ) ≤ 1-(cover j : ℤ) ∧ 1-(cover j : ℤ) ≤ 1 := by omega
  have hpZ : (0 : ℤ) ≤ (active j : ℤ)*(1-(cover j : ℤ)) ∧
      (active j : ℤ)*(1-(cover j : ℤ)) ≤ 1 := by
    constructor
    · exact mul_nonneg (Int.natCast_nonneg _) hcZ.1
    · exact (mul_le_mul (by exact_mod_cast hav : (active j : ℤ) ≤ 1) hcZ.2 hcZ.1 (by norm_num)).trans (by norm_num)
  ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hr, ha, hrc, hac] <;> omega)

def program : Program := [body]

theorem program_meets
    {μ : ℕ → ℤ} {row activePtr n : ℕ} (cover active : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hrow : row+n ≤ lim.space) (hactive : activePtr+n ≤ lim.space)
    (hsep : Apart row n activePtr n)
    (hread : ∀ j < n, μ (row+j) = (cover j : ℤ))
    (hreadActive : ∀ j < n, μ (activePtr+j) = (active j : ℤ))
    (hcover : ∀ j < n, cover j ≤ 1) (hact : ∀ j < n, active j ≤ 1)
    (hword : (1 : ℤ) ≤ lim.word) :
    Meets lim program 0 d [row,activePtr,n] μ (time n)
      (fun _ μ' => (∀ j < n, μ' (activePtr+j) = ((active j*(1-cover j) : ℕ) : ℤ)) ∧
        SameOutside μ μ' activePtr n) :=
  meets rfl cover active hw hrow hactive hsep hread hreadActive hcover hact hword

end ThreeSum.LightCoverUpdate
end

section
/-! unit: Submission.ThreeSum.LightCoverGreedy (from Submission/Submission/ThreeSum/LightCoverGreedy.lean) -/

/-!
# An actual exhaustive finite greedy-cover program

The candidate matrix is read-only. The routine initializes active targets,
computes every candidate score, chooses the first maximum, stores the
chosen index, and removes its covered targets. Its output is exactly the
pre-existing `Cover.greedyChoices` list, including repeated occurrences.
-/

namespace ThreeSum.LightCoverGreedy

open Light BooleanGreedy

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

def out (activePtr rows cols : ℕ) : ℕ := activePtr+cols+rows

def total (rows cols rounds : ℕ) : ℕ := cols+rows+rounds

def roundBody (pSelect pUpdate : ℕ) : Stmt :=
  (Stmt.seq (
  .call pSelect [v 0,v 1,v 5,v 2,v 3] 8 ) (Stmt.seq (
  .store ((Expr.op Op.add (v 6 ) ( v 7))) (v 8) ) (
  .call pUpdate [(Expr.op Op.add (v 0 ) ( (Expr.op Op.mul (v 8 ) ( v 3)))),v 1,v 3] 9
)))

def body (pFill pSelect pUpdate : ℕ) : Stmt :=
  (Stmt.seq (
  .set 5 ((Expr.op Op.add (v 1 ) ( v 3))) ) (Stmt.seq (
  .set 6 ((Expr.op Op.add (v 5 ) ( v 2))) ) (Stmt.seq (
  .call pFill [v 1,v 3,k 1] 9 ) (Stmt.seq (
  .for 7 (v 4) (roundBody pSelect pUpdate) ) (
  .set 0 (v 6)
)))))

def roundTime (rows cols : ℕ) : ℕ :=
  LightCoverSelect.time rows cols+LightCoverUpdate.time cols+200

def time (rows cols rounds : ℕ) : ℕ :=
  fillTime cols+rounds*(roundTime rows cols+8)+100

def Inv (μ : ℕ → ℤ) (matrix : ℕ → ℕ → ℕ)
    (src activePtr rows cols rounds i : ℕ) (σ : State) : Prop :=
  ∃ (r v : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame [src,activePtr,rows,cols,rounds,activePtr+cols,out activePtr rows cols,i,r,v],μ'⟩ ∧
    (∀ j < cols, μ' (activePtr+j) = (active matrix rows cols i j : ℤ)) ∧
    Seg μ' (out activePtr rows cols) ((choices matrix rows cols i).map (fun x : ℕ => (x : ℤ))) ∧
    SameOutside μ μ' activePtr (total rows cols rounds)

structure Procs (P : Program) (pMain : ℕ) where
  pFill : ℕ
  pSelect : ℕ
  pUpdate : ℕ
  fill : P[pFill]? = some fillBody
  select : LightCoverSelect.Procs P pSelect
  update : P[pUpdate]? = some LightCoverUpdate.body
  main : P[pMain]? = some (body pFill pSelect pUpdate)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem Procs.meets {pMain : ℕ} (S : Procs P pMain)
    {μ : ℕ → ℤ} {src activePtr rows cols rounds : ℕ}
    (matrix : ℕ → ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+2 < lim.depth)
    (hrows : 0 < rows)
    (hsrc : src+rows*cols ≤ activePtr)
    (hspace : activePtr+total rows cols rounds ≤ lim.space)
    (hread : ∀ i < rows, ∀ j < cols, μ (src+i*cols+j) = (matrix i j : ℤ))
    (hmatrix : ∀ i < rows, ∀ j < cols, matrix i j ≤ 1)
    (hword : (1 : ℤ) ≤ lim.word) :
    Meets lim P pMain d [src,activePtr,rows,cols,rounds] μ (time rows cols rounds)
      (fun r μ' => r = (out activePtr rows cols : ℤ) ∧
        Seg μ' (out activePtr rows cols) ((choices matrix rows cols rounds).map (fun x : ℕ => (x : ℤ))) ∧
        (∀ j < cols, μ' (activePtr+j) = (active matrix rows cols rounds j : ℤ)) ∧
        SameOutside μ μ' activePtr (total rows cols rounds)) := by
  have hspace' : activePtr+cols+rows+rounds ≤ lim.space := by simpa [total,Nat.add_assoc] using hspace
  have hworkSpace : activePtr+cols+rows ≤ lim.space := by omega
  have hactiveSpace : activePtr+cols ≤ lim.space := by omega
  have houtSpace : out activePtr rows cols+rounds ≤ lim.space := by simpa [out] using hspace'
  apply Meets.of_body S.main
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (activePtr+cols : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, out, roundTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [out, roundTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, out, roundTime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (out activePtr rows cols : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, out, roundTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [out, roundTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, out, roundTime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((fill_meets (d := d+1) (μ := μ) (dst := activePtr) (n := cols) (x := 1) S.fill hw hactiveSpace) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (fill_meets (d := d+1) (μ := μ) (dst := activePtr) (n := cols) (x := 1) S.fill hw hactiveSpace) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, out, roundTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [out, roundTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, out, roundTime] <;> omega)
      on_goal -1 => (rintro vf μ₁ ⟨hfill,hkept⟩; try with_unfolding_none refine Ends.skip ?_))
  refine Ends.pieceThen (Ends.for (T := rounds*(roundTime rows cols+8)+6)
    (Q := fun σ => Inv μ matrix src activePtr rows cols rounds rounds σ)
    (Inv μ matrix src activePtr rows cols rounds) rounds (roundTime rows cols)
    ?_ ?_ ?_ ?_ (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, roundTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [roundTime] <;> first | omega | (ring_nf; omega))))) ?_
  · refine ⟨0,vf,μ₁,?_,?_,?_,?_⟩
    · simp [Inv,update_frame_setLocal,out]
    · intro j hj
      rw [active_zero hj]
      exact (hfill j (by simpa using hj)).trans (List.getElem_replicate ..)
    · simp [choices,Cover.greedyChoices]
    · exact hkept.mono le_rfl (by unfold total; omega)
  · rintro i _ hi _ ⟨r,v,μ',rfl,hactive,written,kept⟩
    have hmread : ∀ a < rows, ∀ j < cols, μ' (src+a*cols+j) = (matrix a j : ℤ) := by
      intro a ha j hj
      have hm : (a+1)*cols ≤ rows*cols := Nat.mul_le_mul_right cols (by omega)
      have haddr : src+a*cols+j < activePtr := by nlinarith
      rw [kept _ (Or.inl haddr)]
      exact hread a ha j hj
    have hchoice := choice_lt (matrix := matrix) (cols := cols) hrows i
    have hcWord : (choice matrix rows cols i : ℤ) ≤ lim.word := by
      have hh : choice matrix rows cols i ≤ lim.space := by omega
      exact (Int.ofNat_le.mpr hh).trans hw
    unfold roundBody
    have hs := S.select.meets (d := d+1) (μ := μ')
      (src := src) (activePtr := activePtr) (work := activePtr+cols) (rows := rows) (cols := cols)
      matrix (active matrix rows cols i) hw (by omega) hrows (by omega) le_rfl
      hworkSpace hmread hactive hmatrix (fun j _ => active_le matrix rows cols i j) hword
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hs _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hs ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, roundTime, LightCoverSelect.time, LightCoverScores.time, LightBooleanDot.time, LightCoverUpdate.time, LightMinimum.time, out, ]; first | omega | (ring_nf; omega)) | omega | (simp [roundTime, LightCoverSelect.time, LightCoverScores.time, LightBooleanDot.time, LightCoverUpdate.time, LightMinimum.time, out] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, roundTime, LightCoverSelect.time, LightCoverScores.time, LightBooleanDot.time, LightCoverUpdate.time, LightMinimum.time, out] <;> omega)
      on_goal -1 => (rintro selected μ₂ ⟨hselected,hkeep₂⟩; try with_unfolding_none refine Ends.skip ?_))
    have hselected' : selected = (choice matrix rows cols i : ℤ) := by
      rw [hselected,choice_eq_least hrows hmatrix i]
    have hactive₂ : ∀ j < cols, μ₂ (activePtr+j) = (active matrix rows cols i j : ℤ) := by
      intro j hj
      rw [hkeep₂ _ (Or.inl (by omega))]
      exact hactive j hj
    have hwritten₂ : Seg μ₂ (out activePtr rows cols)
        ((choices matrix rows cols i).map (fun x : ℕ => (x : ℤ))) :=
      written.of_sameOutside hkeep₂ (Or.inr (by unfold out; omega))
    have hkeep₂full : SameOutside μ μ₂ activePtr (total rows cols rounds) := by
      intro a ha
      rw [hkeep₂ _ (by unfold total at ha; omega)]
      exact kept a ha
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (out activePtr rows cols+i) (choice matrix rows cols i : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hselected', roundTime, LightCoverSelect.time, LightCoverScores.time, LightBooleanDot.time, LightCoverUpdate.time, LightMinimum.time, out, ]; first | omega | (ring_nf; omega)) | omega | (simp [hselected', roundTime, LightCoverSelect.time, LightCoverScores.time, LightBooleanDot.time, LightCoverUpdate.time, LightMinimum.time, out] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hselected', roundTime, LightCoverSelect.time, LightCoverScores.time, LightBooleanDot.time, LightCoverUpdate.time, LightMinimum.time, out] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    let μ₃ := Function.update μ₂ (out activePtr rows cols+i) (choice matrix rows cols i : ℤ)
    have hchoices₃ : Seg μ₃ (out activePtr rows cols)
        ((choices matrix rows cols (i+1)).map (fun x : ℕ => (x : ℤ))) := by
      have hh := hwritten₂.snoc (choice matrix rows cols i : ℤ)
      simpa [choices_succ,List.map_append,List.map_singleton,choices_length,μ₃] using hh
    have hactive₃ : ∀ j < cols, μ₃ (activePtr+j) = (active matrix rows cols i j : ℤ) := by
      intro j hj
      rw [show μ₃ (activePtr+j) = μ₂ (activePtr+j) by
        unfold μ₃; rw [Function.update_of_ne (by unfold out; omega)]]
      exact hactive₂ j hj
    have hkeep₃ : SameOutside μ μ₃ activePtr (total rows cols rounds) :=
      hkeep₂full.update ⟨by unfold out; omega,by unfold out total; omega⟩ _
    have hmul : (choice matrix rows cols i+1)*cols ≤ rows*cols := Nat.mul_le_mul_right cols (by omega)
    have hrow : src+choice matrix rows cols i*cols+cols ≤ activePtr := by nlinarith
    have hrowSpace : src+choice matrix rows cols i*cols+cols ≤ lim.space := by omega
    have hrowRead : ∀ j < cols,
        μ₃ (src+choice matrix rows cols i*cols+j) = (matrix (choice matrix rows cols i) j : ℤ) := by
      intro j hj
      rw [hkeep₃ _ (Or.inl (by omega))]
      exact hread _ hchoice j hj
    have hmulWord : ((choice matrix rows cols i*cols : ℕ) : ℤ) ≤ lim.word := by
      have hh : choice matrix rows cols i*cols ≤ lim.space := by omega
      exact (Int.ofNat_le.mpr hh).trans hw
    have haddr : ((src : ℤ)+(choice matrix rows cols i : ℤ)*cols).toNat =
        src+choice matrix rows cols i*cols := by
      rw [← Nat.cast_mul,← Nat.cast_add,Int.toNat_natCast]
    have hu := LightCoverUpdate.meets (d := d+1) (μ := μ₃)
      (row := src+choice matrix rows cols i*cols) (activePtr := activePtr) (n := cols)
      S.update (matrix (choice matrix rows cols i)) (active matrix rows cols i) hw hrowSpace
      hactiveSpace (Or.inl hrow) hrowRead hactive₃ (hmatrix _ hchoice)
      (fun j _ => active_le matrix rows cols i j) hword
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hu _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hu ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hselected', haddr, μ₃, roundTime, LightCoverSelect.time, LightCoverScores.time, LightBooleanDot.time, LightCoverUpdate.time, LightMinimum.time, out, ]; first | omega | (ring_nf; omega)) | omega | (simp [hselected', haddr, μ₃, roundTime, LightCoverSelect.time, LightCoverScores.time, LightBooleanDot.time, LightCoverUpdate.time, LightMinimum.time, out] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hselected', haddr, μ₃, roundTime, LightCoverSelect.time, LightCoverScores.time, LightBooleanDot.time, LightCoverUpdate.time, LightMinimum.time, out] <;> omega)
      on_goal -1 => (rintro vnew μ₄ ⟨hnewActive,hkeep₄⟩; try with_unfolding_none refine Ends.skip ?_))
    refine ⟨by simp,selected,vnew,μ₄,by simp [update_frame_setLocal],?_,?_,?_⟩
    · intro j hj
      rw [hnewActive j hj,active_succ hrows hmatrix i j hj]
    · exact hchoices₃.of_sameOutside hkeep₄ (Or.inr (by unfold out; omega))
    · intro a ha
      rw [hkeep₄ _ (by unfold total at ha; omega)]
      exact hkeep₃ a ha
  · intro σ hcounter hshape
    exact hshape
  · rintro i _ _ _ ⟨r,v,μ',rfl,_,_,_⟩
    simp
  · rintro σ ⟨r,v,μ',rfl,hactive,written,kept⟩
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (out activePtr rows cols : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, out, roundTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [out, roundTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, out, roundTime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨rfl,written,hactive,kept⟩

def program : Program :=
  [body 1 2 6,fillBody,LightCoverSelect.body 3 5,LightCoverScores.body 4,
    LightBooleanDot.body,LightMinimum.body,LightCoverUpdate.body]

def programProcs : Procs program 0 :=
  ⟨1,2,6,rfl,⟨3,4,5,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

theorem program_meets
    {μ : ℕ → ℤ} {src activePtr rows cols rounds : ℕ}
    (matrix : ℕ → ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+2 < lim.depth)
    (hrows : 0 < rows)
    (hsrc : src+rows*cols ≤ activePtr)
    (hspace : activePtr+total rows cols rounds ≤ lim.space)
    (hread : ∀ i < rows, ∀ j < cols, μ (src+i*cols+j) = (matrix i j : ℤ))
    (hmatrix : ∀ i < rows, ∀ j < cols, matrix i j ≤ 1)
    (hword : (1 : ℤ) ≤ lim.word) :
    Meets lim program 0 d [src,activePtr,rows,cols,rounds] μ (time rows cols rounds)
      (fun r μ' => r = (out activePtr rows cols : ℤ) ∧
        Seg μ' (out activePtr rows cols) ((choices matrix rows cols rounds).map (fun x : ℕ => (x : ℤ))) ∧
        (∀ j < cols, μ' (activePtr+j) = (active matrix rows cols rounds j : ℤ)) ∧
        SameOutside μ μ' activePtr (total rows cols rounds)) :=
  programProcs.meets matrix hw hd hrows hsrc hspace hread hmatrix hword

end ThreeSum.LightCoverGreedy
end

section
/-! unit: Submission.ThreeSum.LightLocalCoverSchedule (from Submission/Submission/ThreeSum/LightLocalCoverSchedule.lean) -/

/-!
# Exact local schedule occurrence indices

The machine's Boolean matrix uses radix-indexed candidate rows and ordered
residue-pair columns. These changes of representation preserve the entire
original local schedule, including ties and repeated selected maps.
-/

namespace ThreeSum.LightLocalCoverSchedule

open Finset LocalHashMoments LocalCoverBounds GlobalEncoding

def rows (h : ℕ) : ℕ := (localPrime h)^(2*(512*h))
def cols (h : ℕ) : ℕ := localPrime h*localPrime h
def candidate (h i : ℕ) : Weight (512*h) (LocalField h) :=
  WeightEnumeration.decodedWeight (512*h) (localPrime h) i
def target (h r : ℕ) : LocalField h × LocalField h :=
  (((r/localPrime h : ℕ) : LocalField h),((r%localPrime h : ℕ) : LocalField h))
def matrix (h i r : ℕ) : ℕ :=
  LocalCoverMatrix.entry (candidate h i) h (localBucketCap h) r
def indices (h : ℕ) : List ℕ :=
  BooleanGreedy.choices (matrix h) (rows h) (cols h) (scheduleSize h)

theorem rows_pos (h : ℕ) : 0 < rows h := Nat.pow_pos (localPrime_pos h)

theorem target_injective (h : ℕ) : Set.InjOn (target h) (range (cols h)) := by
  intro x hx y hy he
  have hx' : x < localPrime h*localPrime h := mem_range.mp hx
  have hy' : y < localPrime h*localPrime h := mem_range.mp hy
  have hxq := (Nat.div_lt_iff_lt_mul (localPrime_pos h)).mpr hx'
  have hyq := (Nat.div_lt_iff_lt_mul (localPrime_pos h)).mpr hy'
  have hxr := Nat.mod_lt x (localPrime_pos h)
  have hyr := Nat.mod_lt y (localPrime_pos h)
  have hq := congrArg (fun z : LocalField h × LocalField h => z.1.val) he
  have hr := congrArg (fun z : LocalField h × LocalField h => z.2.val) he
  simp only [target,ZMod.val_natCast_of_lt hxq,ZMod.val_natCast_of_lt hyq] at hq
  simp only [target,ZMod.val_natCast_of_lt hxr,ZMod.val_natCast_of_lt hyr] at hr
  have hxsum := Nat.mod_add_div x (localPrime h)
  have hysum := Nat.mod_add_div y (localPrime h)
  rw [hq,hr] at hxsum
  exact hxsum.symm.trans hysum

theorem target_surjective (h : ℕ) (u : LocalField h × LocalField h) :
    ∃ r < cols h, target h r = u := by
  obtain ⟨a,b⟩ := u
  have ha := a.val_lt
  have hb := b.val_lt
  refine ⟨a.val*localPrime h+b.val,?_,?_⟩
  · unfold cols
    nlinarith
  · unfold target
    rw [LocalCoverMatrix.radix_div hb,LocalCoverMatrix.radix_mod hb]
    simp only [ZMod.natCast_zmod_val]

theorem target_image (h : ℕ) : (range (cols h)).image (target h) = univ := by
  ext u
  simp only [mem_univ,iff_true]
  obtain ⟨r,hr,he⟩ := target_surjective h u
  exact mem_image.mpr ⟨r,mem_range.mpr hr,he⟩

theorem matrix_covers (h i : ℕ) {r : ℕ} (hr : r < cols h) :
    BooleanGreedy.covers (matrix h) i r ↔
      Covers (512*h) h (localBucketCap h) (candidate h i) (target h r) := by
  have hq := (Nat.div_lt_iff_lt_mul (localPrime_pos h)).mpr hr
  have hm := Nat.mod_lt r (localPrime_pos h)
  have he := LocalCoverMatrix.entry_eq_one_iff (candidate h i) (k := h) (B := localBucketCap h) hq hm
  have hidx : r/localPrime h*localPrime h+r%localPrime h=r := by
    simpa only [Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div r (localPrime h)
  rw [hidx] at he
  exact he

theorem indices_map (h : ℕ) : (indices h).map (candidate h) = localSchedule h := by
  have hc : candidate h = WeightEnumeration.decodedWeight (K := LocalField h) (512*h) (localPrime h) := by
    funext i
    rfl
  have ht := LightLocalCoverTransport.choices_map (matrix h) (candidate h) (target h)
    (Covers (512*h) h (localBucketCap h)) (rows := rows h) (cols := cols h)
    (rows_pos h) (target_injective h) (fun i _ hr => matrix_covers h i hr) (scheduleSize h)
  rw [target_image] at ht
  rw [hc] at ht ⊢
  rw [WeightEnumeration.localSchedule_eq_radix]
  dsimp only [localBucketCap,bucketBound] at ht ⊢
  simp only [indices,rows,scheduleSize,ZMod.card] at ht ⊢
  convert ht using 1
  congr 1

theorem indices_length (h : ℕ) : (indices h).length = scheduleSize h :=
  BooleanGreedy.choices_length ..

theorem indices_lt (h : ℕ) {i : ℕ} (hi : i ∈ indices h) : i < rows h := by
  have hchoices : ∀ t, ∀ j ∈ BooleanGreedy.choices (matrix h) (rows h) (cols h) t, j < rows h := by
    intro t
    induction t with
    | zero => intro j hj; simp [BooleanGreedy.choices,Cover.greedyChoices] at hj
    | succ t ih =>
      intro j hj
      rw [BooleanGreedy.choices_succ,List.mem_append,List.mem_singleton] at hj
      rcases hj with hj | rfl
      · exact ih j hj
      · exact BooleanGreedy.choice_lt (rows_pos h) t
  exact hchoices _ i hi

def candidateAt (h : ℕ) (s : Occurrence h) : ℕ := (indices h).getD s.val 0

theorem candidateAt_lt (h : ℕ) (s : Occurrence h) : candidateAt h s < rows h := by
  have hs : s.val < (indices h).length := by rw [indices_length]; exact s.isLt
  unfold candidateAt
  rw [List.getD_eq_getElem _ _ hs]
  exact indices_lt h (List.getElem_mem hs)

theorem candidateAt_mapAt (h : ℕ) (s : Occurrence h) :
    candidate h (candidateAt h s) = mapAt h s := by
  have hs : s.val < (indices h).length := by rw [indices_length]; exact s.isLt
  have hs' : s.val < (localSchedule h).length := by
    rw [← scheduleSize_eq_length]
    exact s.isLt
  have he := congrArg (fun xs : List (Weight (512*h) (LocalField h)) => xs.getD s.val default) (indices_map h)
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map] using hs),List.getElem_map,
    List.getD_eq_getElem _ _ hs'] at he
  unfold candidateAt mapAt
  rw [List.getD_eq_getElem _ _ hs]
  exact he

theorem leftCount_candidateAt (h : ℕ) (s : Occurrence h) {r : ℕ} (hr : r < localPrime h) :
    LocalCoverMatrix.leftCount (candidate h (candidateAt h s)) h r =
      HashFamily.bucketSize (LocalGraph.leftVertices (512*h) h) (mapAt h s) (r : LocalField h) := by
  unfold LocalCoverMatrix.leftCount
  rw [LocalMaskHashes.left_count _ hr,candidateAt_mapAt]

theorem rightCount_candidateAt (h : ℕ) (s : Occurrence h) {r : ℕ} (hr : r < localPrime h) :
    LocalCoverMatrix.rightCount (candidate h (candidateAt h s)) h r =
      HashFamily.bucketSize (LocalGraph.rightVertices (512*h) h) (mapAt h s) (r : LocalField h) := by
  unfold LocalCoverMatrix.rightCount
  rw [LocalMaskHashes.right_count _ hr,candidateAt_mapAt]

theorem program_meets {lim : Light.Limits} {d : ℕ}
    {μ : ℕ → ℤ} {h src activePtr : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+2 < lim.depth)
    (hsrc : src+rows h*cols h ≤ activePtr)
    (hspace : activePtr+LightCoverGreedy.total (rows h) (cols h) (scheduleSize h) ≤ lim.space)
    (hread : ∀ i < rows h, ∀ r < cols h, μ (src+i*cols h+r) = (matrix h i r : ℤ))
    (hword : (1 : ℤ) ≤ lim.word) :
    Light.Meets lim LightCoverGreedy.program 0 d [src,activePtr,rows h,cols h,scheduleSize h] μ
      (LightCoverGreedy.time (rows h) (cols h) (scheduleSize h))
      (fun r μ' => r = (LightCoverGreedy.out activePtr (rows h) (cols h) : ℤ) ∧
        (∀ s : Occurrence h,
          μ' (LightCoverGreedy.out activePtr (rows h) (cols h)+s.val) = (candidateAt h s : ℤ)) ∧
        Light.SameOutside μ μ' activePtr (LightCoverGreedy.total (rows h) (cols h) (scheduleSize h))) := by
  apply (LightCoverGreedy.program_meets (matrix h) hw hd (rows_pos h) hsrc hspace hread
    (fun _ _ _ _ => LocalCoverMatrix.entry_le ..) hword).mono le_rfl
  intro r μ' ⟨hresult,hsegment,_,hkept⟩
  refine ⟨hresult,?_,hkept⟩
  intro s
  have hs : s.val < (indices h).length := by rw [indices_length]; exact s.isLt
  have he := hsegment s.val (by simpa only [List.length_map,indices] using hs)
  unfold candidateAt
  rw [List.getD_eq_getElem _ _ hs]
  simpa only [List.getElem_map,indices] using he

end ThreeSum.LightLocalCoverSchedule
end

section
/-! unit: Submission.ThreeSum.BlockSourceFlags (from Submission/Submission/ThreeSum/BlockSourceFlags.lean) -/

/-!
# Concrete trimming flags equal the original independent endpoint conditions

The exact greedy occurrence-to-candidate bridge connects retained candidate
bucket tables to the unchanged `mapAt` schedule. A product of row flags is
therefore exactly the original `LeftAllowed` or `RightAllowed` condition.
-/

namespace ThreeSum.BlockSourceFlags

open BlockRows BlockIndex BlockEncoding BlockCoefficientRows
open LocalHashMoments LocalCoverBounds GlobalEncoding

set_option maxHeartbeats 1200000

def candidateIndices (h s : ℕ) : ℕ := (LightLocalCoverSchedule.indices h).getD s 0

@[simp] theorem candidateIndices_fin (h : ℕ) (s : Occurrence h) :
    candidateIndices h s.val = LightLocalCoverSchedule.candidateAt h s := rfl

theorem candidateIndices_lt {h s : ℕ} (hs : s < scheduleSize h) :
    candidateIndices h s < LightLocalCoverSchedule.rows h :=
  LightLocalCoverSchedule.candidateAt_lt h ⟨s,hs⟩

def bits {J L : ℕ} (S : Finset (Coord J L)) : ℕ → ℕ :=
  LightMaskBits.bit (J*L) (SubsetAddress.subsetMask (indexSet S))

def leftCount (h k : ℕ) : ℕ → ℕ :=
  LocalCoverMatrix.leftCount (LightLocalCoverSchedule.candidate h k) h

def rightCount (h k : ℕ) : ℕ → ℕ :=
  LocalCoverMatrix.rightCount (LightLocalCoverSchedule.candidate h k) h

theorem mapRow_extend {h : ℕ} (s : Occurrence h) (b : Bool) :
    mapRow h b s.val = OneHotMask.extend (fun i => (mapAt h s (i,b)).val) := by
  simp only [mapRow,s.isLt,dite_true]

theorem left_row_iff {h J : ℕ} (o : Occurrences h J)
    (S : Finset (Coord J (512*h))) (j : Fin J) :
    LightSourceTrim.rowFlag (512*h) h (localPrime h) (localBucketCap h)
      (occurrenceIndices o) (candidateIndices h) (bits S)
      (mapRow h false) (mapRow h true) (leftCount h) j.val = 1 ↔
        (row S j).card=h ∧
        HashFamily.bucketSize (LocalGraph.leftVertices (512*h) h) (mapAt h (o j))
          (HashFamily.hashValue (mapAt h (o j)) (LocalGraph.leftWord (row S j))) ≤ localBucketCap h := by
  unfold LightSourceTrim.rowFlag LightSourceRowFlag.flag
  rw [occurrenceIndices_fin,candidateIndices_fin]
  change LightSourceFlagTest.flag (LightSourceRowScan.count (BlockSourceRows.bits S j) (512*h)) h
    (leftCount h (LightLocalCoverSchedule.candidateAt h (o j))
      (LightResidues.residue (localPrime h) 1
        (LightSourceRowScan.hash (BlockSourceRows.bits S j) (mapRow h false (o j).val)
          (mapRow h true (o j).val) (512*h) : ℤ))) (localBucketCap h) = 1 ↔ _
  rw [LightSourceFlagTest.flag_eq_one,BlockSourceRows.count_eq_card]
  unfold leftCount
  rw [LightLocalCoverSchedule.leftCount_candidateAt h (o j)
    (LightResidues.residue_lt (localPrime_pos h) 1 _)]
  have he : ((LightResidues.residue (localPrime h) 1
      (LightSourceRowScan.hash (BlockSourceRows.bits S j) (mapRow h false (o j).val)
        (mapRow h true (o j).val) (512*h) : ℤ) : ℕ) : LocalField h) =
      HashFamily.hashValue (mapAt h (o j)) (LocalGraph.leftWord (row S j)) := by
    rw [LightResidueHistogram.residue_zmod (localPrime_pos h),one_mul,
      mapRow_extend,mapRow_extend,BlockSourceRows.left_hash,GlobalEncoding.rawHash_cast]
  rw [he]

theorem right_row_iff {h J : ℕ} (o : Occurrences h J)
    (S : Finset (Coord J (512*h))) (j : Fin J) :
    LightSourceTrim.rowFlag (512*h) h (localPrime h) (localBucketCap h)
      (occurrenceIndices o) (candidateIndices h) (bits S)
      (mapRow h true) (mapRow h false) (rightCount h) j.val = 1 ↔
        (row S j).card=h ∧
        HashFamily.bucketSize (LocalGraph.rightVertices (512*h) h) (mapAt h (o j))
          (HashFamily.hashValue (mapAt h (o j)) (LocalGraph.rightWord (row S j))) ≤ localBucketCap h := by
  unfold LightSourceTrim.rowFlag LightSourceRowFlag.flag
  rw [occurrenceIndices_fin,candidateIndices_fin]
  change LightSourceFlagTest.flag (LightSourceRowScan.count (BlockSourceRows.bits S j) (512*h)) h
    (rightCount h (LightLocalCoverSchedule.candidateAt h (o j))
      (LightResidues.residue (localPrime h) 1
        (LightSourceRowScan.hash (BlockSourceRows.bits S j) (mapRow h true (o j).val)
          (mapRow h false (o j).val) (512*h) : ℤ))) (localBucketCap h) = 1 ↔ _
  rw [LightSourceFlagTest.flag_eq_one,BlockSourceRows.count_eq_card]
  unfold rightCount
  rw [LightLocalCoverSchedule.rightCount_candidateAt h (o j)
    (LightResidues.residue_lt (localPrime_pos h) 1 _)]
  have he : ((LightResidues.residue (localPrime h) 1
      (LightSourceRowScan.hash (BlockSourceRows.bits S j) (mapRow h true (o j).val)
        (mapRow h false (o j).val) (512*h) : ℤ) : ℕ) : LocalField h) =
      HashFamily.hashValue (mapAt h (o j)) (LocalGraph.rightWord (row S j)) := by
    rw [LightResidueHistogram.residue_zmod (localPrime_pos h),one_mul,
      mapRow_extend,mapRow_extend,BlockSourceRows.right_hash,GlobalEncoding.rawHash_cast]
  rw [he]

theorem left_product {h J : ℕ} (o : Occurrences h J) (S : Finset (Coord J (512*h))) :
    SourceFlagProduct.product
      (LightSourceTrim.rowFlag (512*h) h (localPrime h) (localBucketCap h)
        (occurrenceIndices o) (candidateIndices h) (bits S)
        (mapRow h false) (mapRow h true) (leftCount h)) J =
      if LeftAllowed o S then 1 else 0 := by
  apply SourceFlagProduct.product_eq_indicator
  · exact fun _ _ => LightSourceTrim.rowFlag_le ..
  · constructor
    · intro hall j
      exact (left_row_iff o S j).mp (hall j.val j.isLt)
    · intro hall j hj
      exact (left_row_iff o S ⟨j,hj⟩).mpr (hall ⟨j,hj⟩)

theorem right_product {h J : ℕ} (o : Occurrences h J) (S : Finset (Coord J (512*h))) :
    SourceFlagProduct.product
      (LightSourceTrim.rowFlag (512*h) h (localPrime h) (localBucketCap h)
        (occurrenceIndices o) (candidateIndices h) (bits S)
        (mapRow h true) (mapRow h false) (rightCount h)) J =
      if RightAllowed o S then 1 else 0 := by
  apply SourceFlagProduct.product_eq_indicator
  · exact fun _ _ => LightSourceTrim.rowFlag_le ..
  · constructor
    · intro hall j
      exact (right_row_iff o S j).mp (hall j.val j.isLt)
    · intro hall j hj
      exact (right_row_iff o S ⟨j,hj⟩).mpr (hall ⟨j,hj⟩)

end ThreeSum.BlockSourceFlags
end

section
/-! unit: Submission.ThreeSum.LightBlockSourcePreparation (from Submission/Submission/ThreeSum/LightBlockSourcePreparation.lean) -/

/-!
# All original raw endpoints and independent flags from the actual selected maps

This semantic specialization composes the verified coefficient, endpoint,
row-scan, remainder, bucket lookup, and all-block flag constructions.
-/

namespace ThreeSum.LightBlockSourcePreparation

open Light BlockRows BlockIndex BlockEncoding BlockCoefficientRows BlockSourceFlags
open LocalCoverBounds GlobalEncoding

set_option maxHeartbeats 1700000

variable {lim : Limits} {P : Program} {d : ℕ}

theorem meets {pMain : ℕ} (C : LightSourcePreparation.Procs P pMain)
    {μ : ℕ → ℤ} {h J occ maps candidates histL histR masks n coeff0 coeff1 rawLeft rawRight flags
      bitBase rowOut work : ℕ}
    (o : Occurrences h J) (sets : ℕ → Finset (Coord J (512*h)))
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+J*(512*h)+5 ≤ lim.depth)
    (hocc : occ+J ≤ coeff0) (hmaps : maps+2*(512*h)*scheduleSize h ≤ coeff0)
    (hcandidates : candidates+scheduleSize h ≤ coeff0)
    (hleft : histL+LightLocalCoverSchedule.rows h*localPrime h ≤ coeff0)
    (hright : histR+LightLocalCoverSchedule.rows h*localPrime h ≤ coeff0)
    (hmasks : masks+n ≤ coeff0) (hc0 : coeff0+J*(512*h) ≤ coeff1)
    (hc1 : coeff1+J*(512*h) ≤ rawLeft) (hrawLeft : rawLeft+n ≤ rawRight)
    (hrawRight : rawRight+n ≤ flags) (hflags : flags+2*n+2 ≤ bitBase)
    (hbits : bitBase+J*(512*h) ≤ rowOut) (hrowOut : rowOut+2 ≤ work)
    (hspace : LightSourcePreparation.space work J (512*h) (localPrime h) ≤ lim.space)
    (hword : (LightSourcePreparation.word J (512*h) (localPrime h) (localPrime h)
      ((512*h).choose h) (localBucketCap h) : ℤ) ≤ lim.word)
    (hoccRead : ∀ j < J, μ (occ+j) = (occurrenceIndices o j : ℤ))
    (hcandidateRead : ∀ s : Occurrence h,
      μ (candidates+s.val) = (LightLocalCoverSchedule.candidateAt h s : ℤ))
    (hread0 : ∀ s < scheduleSize h, ∀ a < 512*h,
      μ (maps+2*(512*h)*s+a) = (mapRow h false s a : ℤ))
    (hread1 : ∀ s < scheduleSize h, ∀ a < 512*h,
      μ (maps+2*(512*h)*s+512*h+a) = (mapRow h true s a : ℤ))
    (hcountL : ∀ k < LightLocalCoverSchedule.rows h, ∀ r < localPrime h,
      μ (histL+k*localPrime h+r) = (leftCount h k r : ℤ))
    (hcountR : ∀ k < LightLocalCoverSchedule.rows h, ∀ r < localPrime h,
      μ (histR+k*localPrime h+r) = (rightCount h k r : ℤ))
    (hmaskRead : ∀ i < n,
      μ (masks+i) = (SubsetAddress.subsetMask (indexSet (sets i)) : ℤ)) :
    Meets lim P pMain d
      [J,512*h,h,localPrime h,localBucketCap h,occ,maps,candidates,histL,histR,masks,n,
        coeff0,coeff1,rawLeft,rawRight,flags,bitBase,rowOut,work]
      μ (LightSourcePreparation.time n J (512*h) (localPrime h)) (fun _ ν =>
        (∀ i < n, ν (rawLeft+i) = endpointLeft o (sets i)) ∧
        (∀ i < n, ν (rawRight+i) = endpointRight o (sets i)) ∧
        (∀ i < n, ν (flags+i) = (if LeftAllowed o (sets i) then 1 else 0 : ℕ)) ∧
        (∀ i < n, ν (flags+n+i) = (if RightAllowed o (sets i) then 1 else 0 : ℕ)) ∧
        Kept μ ν coeff0) := by
  have hcandidates' : ∀ s < scheduleSize h, μ (candidates+s) = (candidateIndices h s : ℤ) := by
    intro s hs
    exact hcandidateRead ⟨s,hs⟩
  have hboundL : ∀ k < LightLocalCoverSchedule.rows h, ∀ r < localPrime h,
      leftCount h k r ≤ (512*h).choose h := by
    intro k hk r hr
    exact LightHistogram.count_le _ _ _
  have hboundR : ∀ k < LightLocalCoverSchedule.rows h, ∀ r < localPrime h,
      rightCount h k r ≤ (512*h).choose h := by
    intro k hk r hr
    exact LightHistogram.count_le _ _ _
  have run := C.meets (d := d) (μ := μ) (J := J) (L := 512*h) (h := h)
    (p := localPrime h) (cap := localBucketCap h) (occ := occ) (maps := maps)
    (candidates := candidates) (histL := histL) (histR := histR) (masks := masks) (n := n)
    (coeff0 := coeff0) (coeff1 := coeff1) (rawLeft := rawLeft) (rawRight := rawRight)
    (flags := flags) (bitBase := bitBase) (rowOut := rowOut) (work := work)
    (U := localPrime h) (V := (512*h).choose h) (M := scheduleSize h)
    (K := LightLocalCoverSchedule.rows h)
    (occurrenceIndices o) (candidateIndices h) (fun i => SubsetAddress.subsetMask (indexSet (sets i)))
    (mapRow h false) (mapRow h true) (leftCount h) (rightCount h)
    hw hd (localPrime_pos h) (by omega) hocc hmaps hcandidates hleft hright hmasks hc0 hc1 hrawLeft
    hrawRight hflags hbits hrowOut hspace hword (fun _ hj => occurrenceIndices_lt o hj)
    (fun _ hs => candidateIndices_lt hs) hoccRead hcandidates' hread0 hread1
    (fun _ hs _ ha => mapRow_le false hs ha) (fun _ hs _ ha => mapRow_le true hs ha)
    hcountL hcountR hboundL hboundR hmaskRead
    (fun i _ => (SubsetAddress.subsetMask_isMask (indexSet (sets i))).1)
  refine run.mono le_rfl ?_
  rintro r ν ⟨rawL,rawR,left,right,kept⟩
  exact ⟨fun i hi => (rawL i hi).trans (eval_left o (sets i)),
    fun i hi => (rawR i hi).trans (eval_right o (sets i)),
    fun i hi => (left i hi).trans (congrArg (fun n : ℕ => (n : ℤ)) (left_product o (sets i))),
    fun i hi => (right i hi).trans (congrArg (fun n : ℕ => (n : ℤ)) (right_product o (sets i))),kept⟩

end ThreeSum.LightBlockSourcePreparation
end

section
/-! unit: Submission.ThreeSum.LightDownsetEnumeration (from Submission/Submission/ThreeSum/LightDownsetEnumeration.lean) -/

/-!
# Sequential enumeration of a compact downset

This routine invokes the guarded layer enumerator for the successive
cardinalities. Each layer starts immediately after the preceding layer;
the only traversal besides the emitted masks is polynomial in the bit
width. All power-table reads are shared across the layer calls.
-/

namespace ThreeSum.LightDownsetEnumeration

open Light ThreeSum.SubsetAddress ThreeSum.LightSubsetAddress

variable {lim : Limits} {P : Program}

def layers (L : ℕ) : ℕ → List ℕ
  | 0 => []
  | j+1 => layers L j ++ enumerateLayer L j

theorem layers_length (L j : ℕ) : (layers L j).length = layerOffset L j := by
  induction j with
  | zero => simp [layers]
  | succ j ih =>
    simp only [layers,List.length_append,ih,enumerateLayer_length,layerOffset_succ]

theorem layers_eq_through (L j : ℕ) : layers L (j+1) = enumerateThrough L j := by
  induction j with
  | zero => simp [layers,enumerateThrough]
  | succ j ih =>
    change layers L (j+1) ++ enumerateLayer L (j+1) = _
    rw [ih]
    rfl

theorem layers_eq_downset {L cut : ℕ} (hcut : cut ≤ L) :
    layers L (cut+1) = enumerateDownset L cut := by
  simp only [enumerateDownset,Nat.min_eq_left hcut,layers_eq_through]

def budget (L cut : ℕ) : ℕ := 150*((4*L+1)*downsetCap L cut+1)

theorem layer_time_le_budget {L cut j : ℕ} (hcut : cut ≤ L) (hj : j ≤ cut) :
    LightSubsetEnumeration.time L j ≤ budget L cut := by
  have ho := layerOffset_mono L (show j+1 ≤ cut+1 by omega)
  rw [layerOffset_succ] at ho
  have hcap : layerOffset L (cut+1) = downsetCap L cut := by
    simp [downsetCap,Nat.min_eq_left hcut]
  have hc : L.choose j ≤ downsetCap L cut := by omega
  have h := LightSubsetEnumeration.time_bound L j
  exact h.trans (Nat.mul_le_mul_left 150
    (Nat.add_le_add_right (Nat.mul_le_mul_left (4*L+1) hc) 1))

def roundBody (pEnum : ℕ) : Stmt :=
  (Stmt.seq (
  .call pEnum [v 0,v 4,k 0,(Expr.op Op.add (v 2 ) ( v 5)),v 3] 6 ) (
  .set 5 ((Expr.op Op.add (v 5 ) ( v 6)))
))

def body (pEnum : ℕ) : Stmt :=
  (Stmt.seq (
  .set 5 (k 0) ) (Stmt.seq (
  .for 4 ((Expr.op Op.add (v 1 ) ( k 1))) (roundBody pEnum) ) (
  .set 0 (v 5)
)))

def time (L cut : ℕ) : ℕ := (cut+1)*(budget L cut+70)+40

def Inv (μ : ℕ → ℤ) (L cut dst powers j : ℕ) (σ : State) : Prop :=
  ∃ (r : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame [L,cut,dst,powers,j,layerOffset L j,r],μ'⟩ ∧
    SegN μ' dst (layers L j) ∧ SameOutside μ μ' dst (layerOffset L j)

theorem meets {pMain pEnum L cut dst powers d : ℕ} {μ : ℕ → ℤ}
    (hmain : P[pMain]? = some (body pEnum))
    (henum : P[pEnum]? = some (LightSubsetEnumeration.body pEnum))
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hspace : powers+(L+1) ≤ lim.space)
    (hword : ((2^(L+1) : ℕ) : ℤ) ≤ lim.word)
    (hcut : cut ≤ L) (hdst : dst+downsetCap L cut ≤ powers)
    (hpowers : Powers μ powers L) (hd : d+L+1 ≤ lim.depth) :
    Meets lim P pMain d [L,cut,dst,powers] μ (time L cut)
      (fun r μ' => r = (downsetCap L cut : ℤ) ∧
        SegN μ' dst (enumerateDownset L cut) ∧
        SameOutside μ μ' dst (downsetCap L cut)) := by
  have hcap : layerOffset L (cut+1) = downsetCap L cut := by
    simp [downsetCap,Nat.min_eq_left hcut]
  apply Meets.of_body hmain
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, budget, ]; first | omega | (ring_nf; omega)) | omega | (simp [budget] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, budget] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine Ends.pieceThen (Ends.for
    (T := (cut+1)*(budget L cut+70)+20)
    (Q := Inv μ L cut dst powers (cut+1))
    (Inv μ L cut dst powers) (cut+1) (budget L cut+50)
    ?start ?round ?done ?bound (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))) ?after
  case start =>
    refine ⟨0,μ,?_,?_,SameOutside.refl⟩
    · simp [update_frame_setLocal,layerOffset_zero]
      exact (frame_append_zeros [(L : ℤ),cut,dst,powers,0,0] 1).symm
    · exact Seg.nil
  case round =>
    rintro j _ hj _ ⟨r,μ',rfl,hseg,hsame⟩
    have hjcut : j ≤ cut := by omega
    have hpart := layerOffset_mono L (show j+1 ≤ cut+1 by omega)
    rw [layerOffset_succ,hcap] at hpart
    have hpartial : dst+layerOffset L j ≤ powers := by omega
    have hnext : dst+layerOffset L j+L.choose j ≤ powers := by omega
    have hpowers' : Powers μ' powers L := by
      intro i hi
      rw [hsame (powers+i) (Or.inr (by omega))]
      exact hpowers i hi
    have hcall := (LightSubsetEnumeration.meets henum hw hspace hword
      L j 0 (dst+layerOffset L j) μ' le_rfl (by omega) (by simp) hnext hpowers'
      (d+1) (by omega)).mono_time (layer_time_le_budget hcut hjcut)
    unfold roundBody
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hcall _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hcall ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, budget, ]; first | omega | (ring_nf; omega)) | omega | (simp [budget] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, budget] <;> omega)
      on_goal -1 => (rintro n μ₁ ⟨hn,hnew,hsame₁⟩; try with_unfolding_none refine Ends.skip ?_))
    have hnewN : SegN μ₁ (dst+layerOffset L j) (enumerateLayer L j) := by
      simpa [LightSubsetEnumeration.output] using hnew
    have hseg' : SegN μ₁ dst (layers L j) :=
      hseg.of_sameOutside hsame₁ (Or.inl (by rw [layers_length]))
    have hsum : layerOffset L j+L.choose j ≤ lim.space := by omega
    have hsumZ : (layerOffset L j : ℤ)+(L.choose j : ℤ) ≤ lim.word := by
      have hb : (layerOffset L j : ℤ)+(L.choose j : ℤ) ≤ (lim.space : ℤ) := by
        exact_mod_cast hsum
      exact hb.trans hw
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (layerOffset L (j+1) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hn, layerOffset_succ, budget, ]; first | omega | (ring_nf; omega)) | omega | (simp [hn, layerOffset_succ, budget] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hn, layerOffset_succ, budget] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨by simp,n,μ₁,?_,?_,?_⟩
    · simp [update_frame_setLocal]
    · change Seg μ₁ dst (((layers L j) ++ enumerateLayer L j).map _)
      rw [List.map_append,seg_append,List.length_map,layers_length]
      exact ⟨hseg',hnewN⟩
    · exact hsame.then hsame₁ (fun a ha => by
        rw [layerOffset_succ] at ha
        constructor <;> omega)
  case done =>
    intro σ _ hI
    exact hI
  case bound =>
    rintro j _ hj _ ⟨r,μ',rfl,_,_⟩
    ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
  case after =>
    rintro _ ⟨r,μ',rfl,hseg,hsame⟩
    have hcZ : (downsetCap L cut : ℤ) ≤ lim.word := by
      have hb : (downsetCap L cut : ℤ) ≤ (lim.space : ℤ) := by exact_mod_cast (show downsetCap L cut ≤ lim.space by omega)
      exact hb.trans hw
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (downsetCap L cut : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hcap, ]; first | omega | (ring_nf; omega)) | omega | (simp [hcap] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hcap] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨by simp, by simpa only [layers_eq_downset hcut] using hseg,
      by simpa only [hcap] using hsame⟩

theorem time_bound {L cut : ℕ} (hcut : cut ≤ L) :
    time L cut ≤ 1000*(L+1)^2*(downsetCap L cut+1) := by
  have hb : budget L cut+70 ≤ 800*(L+1)*(downsetCap L cut+1) := by
    unfold budget
    nlinarith
  have hm := Nat.mul_le_mul_left (cut+1) hb
  have hc := Nat.mul_le_mul_right (800*(L+1)*(downsetCap L cut+1))
    (Nat.succ_le_succ hcut)
  have hp : 1 ≤ (L+1)^2*(downsetCap L cut+1) :=
    Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (by omega)) (by omega))
  unfold time
  calc
    _ ≤ (L+1)*(800*(L+1)*(downsetCap L cut+1))+40 := Nat.add_le_add_right (hm.trans hc) 40
    _ = 800*((L+1)^2*(downsetCap L cut+1))+40 := by ring
    _ ≤ 1000*((L+1)^2*(downsetCap L cut+1)) := by omega
    _ = _ := by ring

def program : Program := [body 1,LightSubsetEnumeration.body 1]

theorem program_meets {L cut dst powers d : ℕ} {μ : ℕ → ℤ}
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hspace : powers+(L+1) ≤ lim.space)
    (hword : ((2^(L+1) : ℕ) : ℤ) ≤ lim.word)
    (hcut : cut ≤ L) (hdst : dst+downsetCap L cut ≤ powers)
    (hpowers : Powers μ powers L) (hd : d+L+1 ≤ lim.depth) :
    Meets lim program 0 d [L,cut,dst,powers] μ (time L cut)
      (fun r μ' => r = (downsetCap L cut : ℤ) ∧
        SegN μ' dst (enumerateDownset L cut) ∧
        SameOutside μ μ' dst (downsetCap L cut)) :=
  meets rfl rfl hw hspace hword hcut hdst hpowers hd

end ThreeSum.LightDownsetEnumeration
end

section
/-! unit: Submission.ThreeSum.LightDownsetEnumerationSetup (from Submission/Submission/ThreeSum/LightDownsetEnumerationSetup.lean) -/

/-!
# A complete fixed program for compact downset enumeration

The main routine builds one power table and enumerates every layer through
the given cutoff into adjacent output cells. Its specification names the
exact compact list and bounds actual benchmark-language execution time.
-/

namespace ThreeSum.LightDownsetEnumerationSetup

open Light ThreeSum.SubsetAddress ThreeSum.LightSubsetAddress

variable {lim : Limits} {P : Program}

def body (pPowers pDownset : ℕ) : Stmt :=
  (Stmt.seq (
  .call pPowers [v 3,(Expr.op Op.add (v 0 ) ( k 1)),k 2] 4 ) (
  .call pDownset [v 0,v 1,v 2,v 3] 0
))

def time (L cut : ℕ) : ℕ := powTableTime (L+1)+LightDownsetEnumeration.time L cut+40

theorem meets {pMain pPowers pDownset pEnum : ℕ}
    (hmain : P[pMain]? = some (body pPowers pDownset))
    (hpowers : P[pPowers]? = some powTableBody)
    (hdownset : P[pDownset]? = some (LightDownsetEnumeration.body pEnum))
    (henum : P[pEnum]? = some (LightSubsetEnumeration.body pEnum))
    {μ : ℕ → ℤ} {L cut dst work d : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hspace : work+(L+1) ≤ lim.space)
    (hword : ((2^(L+1) : ℕ) : ℤ) ≤ lim.word)
    (hcut : cut ≤ L) (hdst : dst+downsetCap L cut ≤ work)
    (hd : d+L+2 ≤ lim.depth) :
    Meets lim P pMain d [L,cut,dst,work] μ (time L cut)
      (fun r μ' => r = (downsetCap L cut : ℤ) ∧
        SegN μ' dst (enumerateDownset L cut) ∧ Powers μ' work L ∧
        KeptBut μ μ' work dst (downsetCap L cut)) := by
  have hbase : (2 : ℤ) ≤ lim.word := by
    have hb : (2^1 : ℕ) ≤ 2^(L+1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hz : (2 : ℤ) ≤ ((2^(L+1) : ℕ) : ℤ) := by exact_mod_cast hb
    exact hz.trans hword
  apply Meets.of_body hmain
  unfold body time
  have hpow := powTable_meets (d := d+1) (μ := μ) (dst := work)
    (L := L+1) (b := 2) hpowers hw hspace (by
      intro j hj
      have hb : (2^j : ℕ) ≤ 2^(L+1) := Nat.pow_le_pow_right (by decide) hj
      have hz : ((2^j : ℕ) : ℤ) ≤ ((2^(L+1) : ℕ) : ℤ) := by exact_mod_cast hb
      exact hz.trans hword)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hpow _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hpow ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, powTableTime, LightDownsetEnumeration.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [powTableTime, LightDownsetEnumeration.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, powTableTime, LightDownsetEnumeration.time] <;> omega)
      on_goal -1 => (rintro _ μ₁ ⟨hpowSeg,hsame₀⟩; try with_unfolding_none refine Ends.skip ?_))
  have hpowSpec := powers_of_segment hpowSeg
  have hcall := LightDownsetEnumeration.meets (d := d+1) hdownset henum
    hw hspace hword hcut hdst hpowSpec (by omega)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hcall _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hcall ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, powTableTime, LightDownsetEnumeration.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [powTableTime, LightDownsetEnumeration.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, powTableTime, LightDownsetEnumeration.time] <;> omega)
      on_goal -1 => (rintro res μ₂ ⟨hres,hseg,hsame₁⟩; try with_unfolding_none refine Ends.skip ?_))
  refine ⟨by simpa using hres,hseg,?_,?_⟩
  · intro i hi
    change μ₂ (work+i) = _
    rw [hsame₁ (work+i) (Or.inr (by omega))]
    exact hpowSpec i hi
  · intro a ha
    exact (hsame₁ a ha.2).trans (hsame₀ a (Or.inl ha.1))

def program : Program :=
  [body 1 2,powTableBody,LightDownsetEnumeration.body 3,LightSubsetEnumeration.body 3]

theorem program_meets {μ : ℕ → ℤ} {L cut dst work d : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hspace : work+(L+1) ≤ lim.space)
    (hword : ((2^(L+1) : ℕ) : ℤ) ≤ lim.word)
    (hcut : cut ≤ L) (hdst : dst+downsetCap L cut ≤ work)
    (hd : d+L+2 ≤ lim.depth) :
    Meets lim program 0 d [L,cut,dst,work] μ (time L cut)
      (fun r μ' => r = (downsetCap L cut : ℤ) ∧
        SegN μ' dst (enumerateDownset L cut) ∧ Powers μ' work L ∧
        KeptBut μ μ' work dst (downsetCap L cut)) :=
  meets rfl rfl rfl rfl hw hspace hword hcut hdst hd

theorem time_bound {L cut : ℕ} (hcut : cut ≤ L) :
    time L cut ≤ 1200*(L+1)^2*(downsetCap L cut+1) := by
  have h := LightDownsetEnumeration.time_bound hcut
  have hL : L+1 ≤ (L+1)^2*(downsetCap L cut+1) := by
    have hs : L+1 ≤ (L+1)^2 := by
      calc
        L+1 ≤ (L+1)*(L+1) := Nat.le_mul_of_pos_left _ (by omega)
        _ = (L+1)^2 := (pow_two _).symm
    exact hs.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hp : 1 ≤ (L+1)^2*(downsetCap L cut+1) := by omega
  unfold time powTableTime
  have ht : LightDownsetEnumeration.time L cut ≤
      1000*((L+1)^2*(downsetCap L cut+1)) := by simpa only [Nat.mul_assoc] using h
  calc
    _ ≤ 1200*((L+1)^2*(downsetCap L cut+1)) := by omega
    _ = _ := by ring

end ThreeSum.LightDownsetEnumerationSetup
end

section
/-! unit: Submission.ThreeSum.LightRadixDigit (from Submission/Submission/ThreeSum/LightRadixDigit.lean) -/

/-! # An actual radix digit using two local counting divisions -/

namespace ThreeSum.LightRadixDigit

open Light

def body (pDivide : ℕ) : Stmt :=
  (Stmt.seq (
  .call pDivide [v 0,v 1] 3 ) (Stmt.seq (
  .call pDivide [v 3,v 2] 4 ) (
  .set 0 ((Expr.op Op.sub (v 3 ) ( (Expr.op Op.mul (v 4 ) ( v 2)))))
)))

def time (k : ℕ) : ℕ := 40*(k+1)+100
def word (k b p : ℕ) : ℕ := 4*(k+b+p+2)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem meets {pMain pDivide k b p : ℕ}
    (hmain : P[pMain]? = some (body pDivide))
    (hdivide : P[pDivide]? = some LightSmallDivide.body) (μ : ℕ → ℤ)
    (hd : d < lim.depth) (hword : (word k b p : ℤ) ≤ lim.word) :
    Meets lim P pMain d [k,b,p] μ (time k)
      (fun r μ' => r = (((k/b)%p : ℕ) : ℤ) ∧ μ'=μ) := by
  have hq : k/b ≤ k := Nat.div_le_self k b
  have hq2 : (k/b)/p ≤ k/b := Nat.div_le_self (k/b) p
  have hprod : ((k/b)/p)*p ≤ k/b := Nat.div_mul_le_self (k/b) p
  have hbudget (x : ℕ) (hx : x ≤ word k b p) : (x : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr hx).trans hword
  have hw1 := hbudget (k+b+2) (by unfold word; omega)
  have hw2 := hbudget (k/b+p+2) (by unfold word; omega)
  have hkWord := hbudget k (by unfold word; omega)
  have hbWord := hbudget b (by unfold word; omega)
  have hpWord := hbudget p (by unfold word; omega)
  have hqWord := hbudget (k/b) (by unfold word; omega)
  have hq2Word := hbudget ((k/b)/p) (by unfold word; omega)
  have hprodWord : (((k/b)/p : ℕ) : ℤ)*(p : ℤ) ≤ lim.word := by
    exact (by exact_mod_cast hprod : (((k/b)/p : ℕ) : ℤ)*(p : ℤ) ≤ (k/b : ℕ)).trans hqWord
  have hprodNonneg : (0 : ℤ) ≤ (((k/b)/p : ℕ) : ℤ)*(p : ℤ) := by positivity
  have hrem : ((k/b : ℕ) : ℤ)-(((k/b)/p : ℕ) : ℤ)*p = (((k/b)%p : ℕ) : ℤ) := by
    have hh := Nat.mod_add_div (k/b) p
    have he : (k/b)%p+((k/b)/p)*p=k/b := by simpa only [Nat.mul_comm] using hh
    exact_mod_cast (by omega : k/b-((k/b)/p)*p=(k/b)%p)
  have hprodIntWord : (k : ℤ)/(b : ℤ)/(p : ℤ)*(p : ℤ) ≤ lim.word := by
    simpa only [Int.natCast_ediv] using hprodWord
  have hprodIntNonneg : (0 : ℤ) ≤ (k : ℤ)/(b : ℤ)/(p : ℤ)*(p : ℤ) := by
    simpa only [Int.natCast_ediv] using hprodNonneg
  have hremInt : (k : ℤ)/(b : ℤ)-(k : ℤ)/(b : ℤ)/(p : ℤ)*p =
      (((k/b)%p : ℕ) : ℤ) := by
    simpa only [Int.natCast_ediv] using hrem
  have hqNonneg : (0 : ℤ) ≤ (k : ℤ)/(b : ℤ) := by
    rw [← Int.natCast_ediv]
    exact Int.natCast_nonneg _
  have hq2Nonneg : (0 : ℤ) ≤ (k : ℤ)/(b : ℤ)/(p : ℤ) := by
    rw [← Int.natCast_ediv,← Int.natCast_ediv]
    exact Int.natCast_nonneg _
  have hmodWord := hbudget ((k/b)%p) (by
    have hm := Nat.mod_le (k/b) p
    unfold word
    omega)
  have hmodIntNonneg : (0 : ℤ) ≤ (k : ℤ)/(b : ℤ)%(p : ℤ) := by
    exact_mod_cast Nat.zero_le ((k/b)%p)
  have hmodIntWord : (k : ℤ)/(b : ℤ)%(p : ℤ) ≤ lim.word := by
    simpa only [Int.natCast_ediv,Int.natCast_emod] using hmodWord
  have htime1 : LightSmallDivide.time k b ≤ 20*(k+1)+20 := by
    unfold LightSmallDivide.time
    omega
  have htime2 : LightSmallDivide.time (k/b) p ≤ 20*(k+1)+20 := by
    unfold LightSmallDivide.time
    omega
  apply Meets.of_body hmain
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((LightSmallDivide.meets (d := d+1) (a := k) (b := b) hdivide μ hw1) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (LightSmallDivide.meets (d := d+1) (a := k) (b := b) hdivide μ hw1) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightSmallDivide.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightSmallDivide.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightSmallDivide.time] <;> omega)
      on_goal -1 => (rintro q μ₁ ⟨hqval,hmem₁⟩; try with_unfolding_none refine Ends.skip ?_))
  subst μ₁
  subst q
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((LightSmallDivide.meets (d := d+1) (a := k/b) (b := p) hdivide μ hw2) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (LightSmallDivide.meets (d := d+1) (a := k/b) (b := p) hdivide μ hw2) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightSmallDivide.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightSmallDivide.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightSmallDivide.time] <;> omega)
      on_goal -1 => (rintro q2 μ₂ ⟨hq2val,hmem₂⟩; try with_unfolding_none refine Ends.skip ?_))
  subst μ₂
  subst q2
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen ((k/b)%p : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hrem, hremInt, LightSmallDivide.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hrem, hremInt, LightSmallDivide.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hrem, hremInt, LightSmallDivide.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  exact ⟨rfl,rfl⟩

def program : Program := [body 1,LightSmallDivide.body]

theorem program_meets {k b p : ℕ} (μ : ℕ → ℤ)
    (hd : d < lim.depth) (hword : (word k b p : ℤ) ≤ lim.word) :
    Meets lim program 0 d [k,b,p] μ (time k)
      (fun r μ' => r = (((k/b)%p : ℕ) : ℤ) ∧ μ'=μ) :=
  meets rfl rfl μ hd hword

end ThreeSum.LightRadixDigit
end

section
/-! unit: Submission.ThreeSum.LightWeightRow (from Submission/Submission/ThreeSum/LightWeightRow.lean) -/

/-!
# Reading one strided row of an ordered radix weight

The power table is ordinary memory. Each output coefficient is computed by
the checked radix-digit procedure; the caller supplies the table's exact
contents and this procedure preserves every cell outside its output row.
-/

namespace ThreeSum.LightWeightRow

open Light

set_option maxHeartbeats 1200000

def body (pDigit : ℕ) : Stmt :=
  .for 8 (v 7) (
    (Stmt.seq (
    .call pDigit [v 2,M ((Expr.op Op.add (v 3 ) ( ((Expr.op Op.sub (Expr.op Op.sub (v 0 ) ( k 1 )) ( ((Expr.op Op.add (v 4 ) ( (Expr.op Op.mul (v 5 ) ( v 8))))))))))),v 1] 9 ) (
    .store ((Expr.op Op.add (v 6 ) ( v 8))) (v 9))))

def time (n k : ℕ) : ℕ := n*(LightRadixDigit.time k+100)+6
def word (W p k start stride : ℕ) : ℕ :=
  4*(k+p^(W+1)+p+W+start+stride+2)

def Inv (μ : ℕ → ℤ) (W p k powers start stride dst n i : ℕ) (σ : State) : Prop :=
  ∃ (r : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame [W,p,k,powers,start,stride,dst,n,i,r],μ'⟩ ∧
    (∀ j < i, μ' (dst+j) = (WeightEnumeration.digit p W k (start+stride*j) : ℤ)) ∧
    SameOutside μ μ' dst n

variable {lim : Limits} {P : Program} {d : ℕ}

theorem meets {pMain pDigit pDivide : ℕ}
    (hmain : P[pMain]? = some (body pDigit))
    (hdigit : P[pDigit]? = some (LightRadixDigit.body pDivide))
    (hdivide : P[pDivide]? = some LightSmallDivide.body)
    {μ : ℕ → ℤ} {W p k powers start stride dst n : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+1 < lim.depth) (hp : 1 ≤ p)
    (hspace : dst+n ≤ lim.space) (hpowers : powers+(W+1) ≤ lim.space)
    (hsep : Apart powers (W+1) dst n)
    (hword : (word W p k start stride : ℤ) ≤ lim.word)
    (hcoords : ∀ i < n, start+stride*i < W)
    (hread : ∀ e ≤ W, μ (powers+e) = ((p^e : ℕ) : ℤ)) :
    Meets lim P pMain d [W,p,k,powers,start,stride,dst,n] μ (time n k)
      (fun _ μ' =>
        (∀ i < n, μ' (dst+i) = (WeightEnumeration.digit p W k (start+stride*i) : ℤ)) ∧
        SameOutside μ μ' dst n) := by
  have hbudget (x : ℕ) (hx : x ≤ word W p k start stride) : (x : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr hx).trans hword
  have hkWord := hbudget k (by unfold word; omega)
  have hpWord := hbudget p (by unfold word; omega)
  have hstrideWord := hbudget stride (by unfold word; omega)
  have hstartWord := hbudget start (by unfold word; omega)
  have hWWord := hbudget W (by unfold word; omega)
  have h1Word := hbudget 1 (by unfold word; omega)
  apply Meets.of_body hmain
  unfold body time
  refine Ends.for (Inv μ W p k powers start stride dst n) n
    (LightRadixDigit.time k+92) ?_ ?_ ?_ ?_
  · refine ⟨0,μ,?_,?_,SameOutside.refl⟩
    · exact congrArg (fun loc => (⟨loc,μ⟩ : State))
        ((update_frame_setLocal _ _ _).trans (frame_append_zeros _ 1).symm)
    · intro i hi; omega
  · rintro i _ hi _ ⟨r,μ',rfl,written,kept⟩
    have hc := hcoords i hi
    let e := W-1-(start+stride*i)
    have he : e ≤ W := by unfold e; omega
    have hpbound : p^e ≤ p^(W+1) := Nat.pow_le_pow_right hp (by omega)
    have hpWord' := hbudget (p^e) (by unfold word; omega)
    have hmulWord : (stride : ℤ)*i ≤ lim.word := by
      have hh : stride*i ≤ W := by omega
      exact (by exact_mod_cast hh : (stride : ℤ)*i ≤ (W : ℤ)).trans hWWord
    have hmulNonneg : (0 : ℤ) ≤ (stride : ℤ)*i := by positivity
    have hcZ : (start : ℤ)+(stride : ℤ)*i < W := by exact_mod_cast hc
    have hsub : (W : ℤ)-1-((start : ℤ)+(stride : ℤ)*i) = (e : ℤ) := by
      have hs : e+(start+stride*i)+1=W := by unfold e; omega
      have hsZ : (e : ℤ)+((start : ℤ)+(stride : ℤ)*i)+1=W := by exact_mod_cast hs
      omega
    have haddr : ((powers : ℤ)+((W : ℤ)-1-((start : ℤ)+(stride : ℤ)*i))).toNat = powers+e := by
      rw [hsub,← Nat.cast_add,Int.toNat_natCast]
    have hpower : μ' (powers+e) = ((p^e : ℕ) : ℤ) := by
      rw [kept _ (by omega)]
      exact hread e he
    have hcallWord : (LightRadixDigit.word k (p^e) p : ℤ) ≤ lim.word := by
      apply hbudget
      unfold LightRadixDigit.word word
      omega
    have hcall := LightRadixDigit.meets (d := d+1) (k := k) (b := p^e) (p := p)
      hdigit hdivide μ' (by omega) hcallWord
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hcall _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hcall ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, haddr, hsub, hpower, e, LightRadixDigit.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [haddr, hsub, hpower, e, LightRadixDigit.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, haddr, hsub, hpower, e, LightRadixDigit.time] <;> omega)
      on_goal -1 => (rintro value μ₁ ⟨hvalue,hmem⟩; try with_unfolding_none refine Ends.skip ?_))
    subst μ₁
    have hv : value = (WeightEnumeration.digit p W k (start+stride*i) : ℤ) := hvalue
    have hvBound : WeightEnumeration.digit p W k (start+stride*i) ≤ k :=
      (Nat.mod_le _ _).trans (Nat.div_le_self _ _)
    have hvWord : (WeightEnumeration.digit p W k (start+stride*i) : ℤ) ≤ lim.word :=
      (Int.ofNat_le.mpr hvBound).trans hkWord
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (dst+i) (WeightEnumeration.digit p W k (start+stride*i) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv, LightRadixDigit.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hv, LightRadixDigit.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hv, LightRadixDigit.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨by simp,value,
      Function.update μ' (dst+i) (WeightEnumeration.digit p W k (start+stride*i) : ℤ),
      by simp [update_frame_setLocal],?_,kept.update ⟨by omega,by omega⟩ _⟩
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · rw [Function.update_of_ne (by omega)]
      exact written j hj
    · simp
  · rintro _ _ ⟨r,μ',rfl,written,kept⟩
    exact ⟨written,kept⟩
  · rintro i _ _ _ ⟨r,μ',rfl,_,_⟩
    ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)

def program : Program := [body 1,LightRadixDigit.body 2,LightSmallDivide.body]

theorem program_meets
    {μ : ℕ → ℤ} {W p k powers start stride dst n : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+1 < lim.depth) (hp : 1 ≤ p)
    (hspace : dst+n ≤ lim.space) (hpowers : powers+(W+1) ≤ lim.space)
    (hsep : Apart powers (W+1) dst n)
    (hword : (word W p k start stride : ℤ) ≤ lim.word)
    (hcoords : ∀ i < n, start+stride*i < W)
    (hread : ∀ e ≤ W, μ (powers+e) = ((p^e : ℕ) : ℤ)) :
    Meets lim program 0 d [W,p,k,powers,start,stride,dst,n] μ (time n k)
      (fun _ μ' =>
        (∀ i < n, μ' (dst+i) = (WeightEnumeration.digit p W k (start+stride*i) : ℤ)) ∧
        SameOutside μ μ' dst n) :=
  meets rfl rfl rfl hw hd hp hspace hpowers hsep hword hcoords hread

end ThreeSum.LightWeightRow
end

section
/-! unit: Submission.ThreeSum.LightWeightDecode (from Submission/Submission/ThreeSum/LightWeightDecode.lean) -/

/-!
# Actual decoding of the unchanged ordered hash-weight enumeration

The five-procedure program constructs its own power table, then decodes
the even and odd coordinates into two contiguous coefficient rows. The
digits are exactly those of `WeightEnumeration.decodedWeight`, which is
already proved equal to the original `allWeights` enumeration in order.
-/

namespace ThreeSum.LightWeightDecode

open Light

def body (pPowers pRow : ℕ) : Stmt :=
  (Stmt.seq (
  .set 5 ((Expr.op Op.mul (k 2 ) ( v 0))) ) (Stmt.seq (
  .call pPowers [v 4,(Expr.op Op.add (v 5 ) ( k 1)),v 1] 6 ) (Stmt.seq (
  .call pRow [v 5,v 1,v 2,v 4,k 0,k 2,v 3,v 0] 6 ) (
  .call pRow [v 5,v 1,v 2,v 4,k 1,k 2,(Expr.op Op.add (v 3 ) ( v 0)),v 0] 6
))))

def time (L k : ℕ) : ℕ := powTableTime (2*L+1)+2*LightWeightRow.time L k+120
def word (L p k : ℕ) : ℕ := LightWeightRow.word (2*L) p k 1 2

def Rows (μ : ℕ → ℤ) (dst L p k : ℕ) : Prop :=
  ∀ i < L,
    μ (dst+i) = (WeightEnumeration.digit p (2*L) k (2*i) : ℤ) ∧
    μ (dst+L+i) = (WeightEnumeration.digit p (2*L) k (2*i+1) : ℤ)

structure Procs (P : Program) (pMain : ℕ) where
  pPowers : ℕ
  pRow : ℕ
  pDigit : ℕ
  pDivide : ℕ
  powers : P[pPowers]? = some powTableBody
  row : P[pRow]? = some (LightWeightRow.body pDigit)
  digit : P[pDigit]? = some (LightRadixDigit.body pDivide)
  divide : P[pDivide]? = some LightSmallDivide.body
  main : P[pMain]? = some (body pPowers pRow)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem Procs.meets {pMain : ℕ} (S : Procs P pMain)
    {μ : ℕ → ℤ} {L p k dst work : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+2 < lim.depth) (hp : 1 ≤ p)
    (hdst : dst+2*L ≤ work) (hspace : work+(2*L+1) ≤ lim.space)
    (hword : (word L p k : ℤ) ≤ lim.word) :
    Meets lim P pMain d [L,p,k,dst,work] μ (time L k)
      (fun _ μ' => Rows μ' dst L p k ∧
        (∀ e ≤ 2*L, μ' (work+e) = ((p^e : ℕ) : ℤ)) ∧
        KeptBut μ μ' work dst (2*L)) := by
  have hbudget (x : ℕ) (hx : x ≤ word L p k) : (x : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr hx).trans hword
  have hpWord := hbudget p (by unfold word LightWeightRow.word; omega)
  have hkWord := hbudget k (by unfold word LightWeightRow.word; omega)
  have hWWord := hbudget (2*L) (by unfold word LightWeightRow.word; omega)
  have hWWordZ : (2 : ℤ)*L ≤ lim.word := by exact_mod_cast hWWord
  have h2Word := hbudget 2 (by unfold word LightWeightRow.word; omega)
  have hpows : ∀ e ≤ 2*L+1, ((p^e : ℕ) : ℤ) ≤ lim.word := by
    intro e he
    have hh := Nat.pow_le_pow_right hp he
    apply hbudget
    unfold word LightWeightRow.word
    omega
  apply Meets.of_body S.main
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (2*L : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightWeightRow.time, LightRadixDigit.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightWeightRow.time, LightRadixDigit.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightWeightRow.time, LightRadixDigit.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((powTable_meets (d := d+1) (μ := μ) (dst := work) (L := 2*L+1) (b := p) S.powers hw hspace hpows) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (powTable_meets (d := d+1) (μ := μ) (dst := work) (L := 2*L+1) (b := p) S.powers hw hspace hpows) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightWeightRow.time, LightRadixDigit.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightWeightRow.time, LightRadixDigit.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightWeightRow.time, LightRadixDigit.time] <;> omega)
      on_goal -1 => (rintro value₀ μ₁ ⟨hpow,hkeep₀⟩; try with_unfolding_none refine Ends.skip ?_))
  have hpow₁ : ∀ e ≤ 2*L, μ₁ (work+e) = ((p^e : ℕ) : ℤ) := by
    intro e he
    exact (hpow e (by simp; omega)).trans (getElem_powList _)
  have hword₀ : (LightWeightRow.word (2*L) p k 0 2 : ℤ) ≤ lim.word := by
    have hh : LightWeightRow.word (2*L) p k 0 2 ≤ word L p k := by
      unfold word LightWeightRow.word
      omega
    exact (Int.ofNat_le.mpr hh).trans hword
  have hrow₀ := LightWeightRow.meets (d := d+1) (μ := μ₁)
    (W := 2*L) (p := p) (k := k) (powers := work) (start := 0) (stride := 2)
    (dst := dst) (n := L) S.row S.digit S.divide hw (by omega) hp (by omega)
    hspace (Or.inr (by omega)) hword₀ (by intro i hi; omega) hpow₁
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hrow₀ _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hrow₀ ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightWeightRow.time, LightRadixDigit.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightWeightRow.time, LightRadixDigit.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightWeightRow.time, LightRadixDigit.time] <;> omega)
      on_goal -1 => (rintro value₁ μ₂ ⟨hrowValues₀,hkeep₁⟩; try with_unfolding_none refine Ends.skip ?_))
  have hpow₂ : ∀ e ≤ 2*L, μ₂ (work+e) = ((p^e : ℕ) : ℤ) := by
    intro e he
    rw [hkeep₁ _ (Or.inr (by omega))]
    exact hpow₁ e he
  have hrow₁ := LightWeightRow.meets (d := d+1) (μ := μ₂)
    (W := 2*L) (p := p) (k := k) (powers := work) (start := 1) (stride := 2)
    (dst := dst+L) (n := L) S.row S.digit S.divide hw (by omega) hp (by omega)
    hspace (Or.inr (by omega)) hword (by intro i hi; omega) hpow₂
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hrow₁ _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hrow₁ ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightWeightRow.time, LightRadixDigit.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightWeightRow.time, LightRadixDigit.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightWeightRow.time, LightRadixDigit.time] <;> omega)
      on_goal -1 => (rintro value₂ μ₃ ⟨hrowValues₁,hkeep₂⟩; try with_unfolding_none refine Ends.skip ?_))
  change Rows μ₃ dst L p k ∧
    (∀ e ≤ 2*L, μ₃ (work+e) = ((p^e : ℕ) : ℤ)) ∧ KeptBut μ μ₃ work dst (2*L)
  refine ⟨?_,?_,?_⟩
  · intro i hi
    constructor
    · rw [hkeep₂ _ (Or.inl (by omega))]
      simpa only [Nat.zero_add] using hrowValues₀ i hi
    · simpa only [Nat.add_comm 1] using hrowValues₁ i hi
  · intro e he
    rw [hkeep₂ _ (Or.inr (by omega))]
    exact hpow₂ e he
  · intro a ⟨ha,hout⟩
    rw [hkeep₂ _ (by omega),hkeep₁ _ (by omega)]
    exact hkeep₀ a (Or.inl ha)

def program : Program :=
  [body 1 2,powTableBody,LightWeightRow.body 3,LightRadixDigit.body 4,LightSmallDivide.body]

def programProcs : Procs program 0 := ⟨1,2,3,4,rfl,rfl,rfl,rfl,rfl⟩

theorem program_meets
    {μ : ℕ → ℤ} {L p k dst work : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+2 < lim.depth) (hp : 1 ≤ p)
    (hdst : dst+2*L ≤ work) (hspace : work+(2*L+1) ≤ lim.space)
    (hword : (word L p k : ℤ) ≤ lim.word) :
    Meets lim program 0 d [L,p,k,dst,work] μ (time L k)
      (fun _ μ' => Rows μ' dst L p k ∧
        (∀ e ≤ 2*L, μ' (work+e) = ((p^e : ℕ) : ℤ)) ∧
        KeptBut μ μ' work dst (2*L)) :=
  programProcs.meets hw hd hp hdst hspace hword

theorem Rows.decodedWeight {μ : ℕ → ℤ} {dst L p k : ℕ}
    (hrows : Rows μ dst L p k) (i : Fin L) :
    μ (dst+i.val) = ((WeightEnumeration.decodedWeight (K := ZMod p) L p k (i,false)).val : ℤ) ∧
    μ (dst+L+i.val) = ((WeightEnumeration.decodedWeight (K := ZMod p) L p k (i,true)).val : ℤ) := by
  simpa only [WeightEnumeration.decodedWeight_val,WeightEnumeration.coordinateIndex,
    Bool.false_eq_true,ite_false,ite_true,Nat.add_zero] using hrows i.val i.isLt

theorem time_bound (L k : ℕ) : time L k ≤ 600*(L+1)*(k+1) := by
  unfold time LightWeightRow.time LightRadixDigit.time powTableTime
  nlinarith

end ThreeSum.LightWeightDecode
end

section
/-! unit: Submission.ThreeSum.LightLocalCoverHashHistogram (from Submission/Submission/ThreeSum/LightLocalCoverHashHistogram.lean) -/

/-!
# Preserving completed candidate tables during local hash construction

This proves a stronger preservation conclusion for the existing actual
hash/residue/histogram program, with its original input and resource
conditions. It lets successive local candidates retain earlier coefficient,
histogram, and cover-matrix rows above the temporary raw/code arrays.
-/

namespace ThreeSum.LightLocalCoverHashHistogram

open Light LightHashHistogram

def Preserved (μ ν : ℕ → ℤ) (work raw codes hist n p : ℕ) : Prop :=
  ∀ a, a < work → Outside raw n a → Outside codes n a → Outside hist p a → ν a = μ a

variable {lim : Limits} {P : Program} {d : ℕ}

theorem meets {pMain : ℕ} (S : LightHashHistogram.Procs P pMain)
    {μ : ℕ → ℤ} {L masks raw codes hist n src0 src1 p work U : ℕ}
    (mask w0 w1 : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+L+2 ≤ lim.depth)
    (hp : 0 < p) (hspace : space work L U ≤ lim.space)
    (hmasks : masks+n ≤ raw) (hsrc0 : src0+L ≤ raw) (hsrc1 : src1+L ≤ raw)
    (hraw : raw+n ≤ codes) (hcodes : codes+n ≤ hist) (hhist : hist+p ≤ work)
    (hword : (word L p U : ℤ) ≤ lim.word)
    (hmaskRead : ∀ i < n, μ (masks+i) = (mask i : ℤ))
    (hmaskLt : ∀ i < n, mask i < 2^L)
    (hread0 : ∀ i < L, μ (src0+i) = (w0 i : ℤ))
    (hread1 : ∀ i < L, μ (src1+i) = (w1 i : ℤ))
    (hbound0 : ∀ i < L, w0 i ≤ U) (hbound1 : ∀ i < L, w1 i ≤ U) :
    Meets lim P pMain d [L,masks,raw,codes,hist,n,src0,src1,p,work] μ (time L n p U)
      (fun _ μ' =>
        (∀ i < n, μ' (codes+i) = (code L p mask w0 w1 i : ℤ)) ∧
        (∀ r < p, μ' (hist+r) = (LightHistogram.count (code L p mask w0 w1) r n : ℤ)) ∧
        Kept μ μ' raw ∧ Preserved μ μ' work raw codes hist n p) := by
  have hspow : work+(L+1) ≤ lim.space :=
    (Nat.add_le_add_left (le_max_left _ _) work).trans hspace
  have hsmod : work+(Nat.log 2 (L*U+1)+2) ≤ lim.space :=
    (Nat.add_le_add_left (le_max_right _ _) work).trans hspace
  have hsw : work ≤ lim.space := by omega
  have hhashWord : (LightOneHot.word L U : ℤ) ≤ lim.word := by
    have hh : LightOneHot.word L U ≤ word L p U := by unfold word; omega
    exact (Int.ofNat_le.mpr hh).trans hword
  have hmodWord : (4*(L*U : ℕ)+4*p+16 : ℤ) ≤ lim.word := by
    have hh : 4*(L*U)+4*p+16 ≤ word L p U := by unfold word; omega
    exact (by exact_mod_cast hh : (4*(L*U : ℕ)+4*p+16 : ℤ) ≤ (word L p U : ℤ)).trans hword
  apply Meets.of_body S.main
  unfold body time
  have hh := LightMaskHashes.meets (d := d+1) (μ := μ) (L := L) (masks := masks)
    (dst := raw) (n := n) (src0 := src0) (src1 := src1) (work := work) (U := U)
    S.hashes S.powers S.onehot mask w0 w1 hw (by omega) hspow hmasks hsrc0 hsrc1
    (by omega) hhashWord hmaskRead hmaskLt hread0 hread1 hbound0 hbound1
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hh _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hh ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskHashes.time, LightOneHot.time, LightResidues.residuesTime, LightResidues.residueBudget, LightHistogram.histogramTime, LightHistogram.countTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightMaskHashes.time, LightOneHot.time, LightResidues.residuesTime, LightResidues.residueBudget, LightHistogram.histogramTime, LightHistogram.countTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightMaskHashes.time, LightOneHot.time, LightResidues.residuesTime, LightResidues.residueBudget, LightHistogram.histogramTime, LightHistogram.countTime] <;> omega)
      on_goal -1 => (rintro value₀ μ₁ ⟨rawValues,_,kept₁⟩; try with_unfolding_none refine Ends.skip ?_))
  have hrawBound : ∀ i < n, |μ₁ (raw+i)| ≤ ((L*U : ℕ) : ℤ) := by
    intro i hi
    rw [rawValues i hi,abs_of_nonneg (Int.natCast_nonneg _)]
    exact Int.ofNat_le.mpr (OneHotMask.eval_le (m := mask i) hbound0 hbound1)
  have hr := LightResidues.residues_meets (d := d+1) (μ := μ₁)
    (src := raw) (dst := codes) (n := n) (p := p) (work := work) (U := L*U) (c := 1)
    S.residues S.emod hw (by omega) hp (by omega) (by omega) hsmod (Or.inl hraw)
    (by norm_num) hmodWord hrawBound
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hr _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hr ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskHashes.time, LightOneHot.time, LightResidues.residuesTime, LightResidues.residueBudget, LightHistogram.histogramTime, LightHistogram.countTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightMaskHashes.time, LightOneHot.time, LightResidues.residuesTime, LightResidues.residueBudget, LightHistogram.histogramTime, LightHistogram.countTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightMaskHashes.time, LightOneHot.time, LightResidues.residuesTime, LightResidues.residueBudget, LightHistogram.histogramTime, LightHistogram.countTime] <;> omega)
      on_goal -1 => (rintro value₁ μ₂ ⟨residueValues,kept₂⟩; try with_unfolding_none refine Ends.skip ?_))
  have hcodeValues : ∀ i < n, μ₂ (codes+i) = (code L p mask w0 w1 i : ℤ) := by
    intro i hi
    rw [residueValues i hi,rawValues i hi]
    rfl
  have hcodeLt : ∀ i < n, code L p mask w0 w1 i < p := by
    intro i hi
    exact LightResidues.residue_lt hp 1 _
  have hh := LightHistogram.histogram_meets (d := d+1) (μ := μ₂)
    (src := codes) (dst := hist) (n := n) (p := p) S.hist S.fill
    (code L p mask w0 w1) hw (by omega) (by omega) (by omega) (Or.inl hcodes)
    hcodeValues hcodeLt
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hh _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hh ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskHashes.time, LightOneHot.time, LightResidues.residuesTime, LightResidues.residueBudget, LightHistogram.histogramTime, LightHistogram.countTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightMaskHashes.time, LightOneHot.time, LightResidues.residuesTime, LightResidues.residueBudget, LightHistogram.histogramTime, LightHistogram.countTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightMaskHashes.time, LightOneHot.time, LightResidues.residuesTime, LightResidues.residueBudget, LightHistogram.histogramTime, LightHistogram.countTime] <;> omega)
      on_goal -1 => (rintro value₂ μ₃ ⟨counts,kept₃⟩; try with_unfolding_none refine Ends.skip ?_))
  refine ⟨?_,counts,?_,?_⟩
  · intro i hi
    change μ₃ (codes+i) = _
    rw [kept₃ _ (Or.inl (by omega))]
    exact hcodeValues i hi
  · intro a ha
    change μ₃ a = μ a
    rw [kept₃ _ (Or.inl (by omega)),kept₂ _ ⟨by omega,Or.inl (by omega)⟩]
    exact kept₁ a ⟨by omega,Or.inl ha⟩
  · intro a ha hrawOut hcodeOut hhistOut
    change μ₃ a = μ a
    rw [kept₃ a hhistOut,kept₂ a ⟨ha,hcodeOut⟩]
    exact kept₁ a ⟨ha,hrawOut⟩

end ThreeSum.LightLocalCoverHashHistogram
end

section
/-! unit: Submission.ThreeSum.LightLocalCoverRow (from Submission/Submission/ThreeSum/LightLocalCoverRow.lean) -/

/-!
# Actual construction of one retained local-cover row

The program constructs all pair keys and trimming flags, clears the output
row, and marks exactly the keys with retained representations. Repeated
representations are handled by the support operation. Earlier matrix rows
and inputs below the scratch boundary are preserved.
-/

namespace ThreeSum.LightLocalCoverRow

open Light

def body (pPair pSupport : ℕ) : Stmt :=
  (Stmt.seq (
  .call pPair [v 0,v 1,v 2,v 3,v 4,v 10,v 6,v 7,v 8,v 9] 11 ) (
  .call pSupport [v 10,(Expr.op Op.add (v 10 ) ( (Expr.op Op.mul (v 6 ) ( v 6)))),v 5,(Expr.op Op.mul (v 6 ) ( v 6)),(Expr.op Op.mul (v 8 ) ( v 8))] 11
))

def time (L n p : ℕ) : ℕ :=
  LightPairFlags.time L n+LightSupportMark.time (n*n) (p*p)+100

structure Procs (P : Program) (pMain : ℕ) where
  pPair : ℕ
  pDivide : ℕ
  pDot : ℕ
  pTrim : ℕ
  pSupport : ℕ
  pFill : ℕ
  pair : P[pPair]? = some (LightPairFlags.body pDivide pDot pTrim)
  divide : P[pDivide]? = some LightSmallDivide.body
  dot : P[pDot]? = some LightBooleanDot.body
  trim : P[pTrim]? = some LightTrimTest.body
  support : P[pSupport]? = some (LightSupportMark.body pFill)
  fill : P[pFill]? = some fillBody
  main : P[pMain]? = some (body pPair pSupport)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem Procs.meets {pMain : ℕ} (S : Procs P pMain)
    {μ : ℕ → ℤ} {bitPtr leftPtr rightPtr leftHist rightHist dst n L p cap keys : ℕ}
    (bits : ℕ → ℕ → ℕ) (left right leftCount rightCount : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+1 < lim.depth) (hn : 0 < n) (hp : 0 < p)
    (hbits : bitPtr+n*L ≤ keys) (hleft : leftPtr+n ≤ keys) (hright : rightPtr+n ≤ keys)
    (hleftHist : leftHist+p ≤ keys) (hrightHist : rightHist+p ≤ keys)
    (hdst : dst+p*p ≤ keys) (hspace : keys+2*(n*n) ≤ lim.space)
    (hword : (LightPairFlags.word L n p cap : ℤ) ≤ lim.word)
    (hbitsRead : ∀ i < n, ∀ j < L, μ (bitPtr+i*L+j) = (bits i j : ℤ))
    (hbitsValue : ∀ i < n, ∀ j < L, bits i j ≤ 1)
    (hleftRead : ∀ i < n, μ (leftPtr+i) = (left i : ℤ))
    (hrightRead : ∀ i < n, μ (rightPtr+i) = (right i : ℤ))
    (hleftLt : ∀ i < n, left i < p) (hrightLt : ∀ i < n, right i < p)
    (hleftCount : ∀ r < p, μ (leftHist+r) = (leftCount r : ℤ))
    (hrightCount : ∀ r < p, μ (rightHist+r) = (rightCount r : ℤ))
    (hleftBound : ∀ r < p, leftCount r ≤ n) (hrightBound : ∀ r < p, rightCount r ≤ n) :
    Meets lim P pMain d [bitPtr,leftPtr,rightPtr,leftHist,rightHist,dst,n,L,p,cap,keys] μ (time L n p)
      (fun _ μ' =>
        (∀ r < p*p, μ' (dst+r) =
          (LightSupportMark.bit (LightPairFlags.pairKey n p left right)
            (LightPairFlags.pairFlag L n cap bits left right leftCount rightCount) r (n*n) : ℤ)) ∧
        KeptBut μ μ' keys dst (p*p)) := by
  have hbudget (x : ℕ) (hx : x ≤ LightPairFlags.word L n p cap) : (x : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr hx).trans hword
  have hnWord := hbudget n (by unfold LightPairFlags.word; omega)
  have hpWord := hbudget p (by unfold LightPairFlags.word; omega)
  have hLWord := hbudget L (by unfold LightPairFlags.word; omega)
  have hcapWord := hbudget cap (by unfold LightPairFlags.word; omega)
  have heWord := hbudget (n*n) (by unfold LightPairFlags.word; omega)
  have htWord := hbudget (p*p) (by unfold LightPairFlags.word; omega)
  have h1Word := hbudget 1 (by unfold LightPairFlags.word; omega)
  have heWordZ : (n : ℤ)*n ≤ lim.word := by exact_mod_cast heWord
  have htWordZ : (p : ℤ)*p ≤ lim.word := by exact_mod_cast htWord
  apply Meets.of_body S.main
  unfold body time
  have hpair := LightPairFlags.meets (d := d+1) (μ := μ) (bitPtr := bitPtr)
    (leftPtr := leftPtr) (rightPtr := rightPtr) (leftHist := leftHist) (rightHist := rightHist)
    (dst := keys) (n := n) (L := L) (p := p) (cap := cap)
    S.pair S.divide S.dot S.trim bits left right leftCount rightCount
    hw (by omega) hn hp hbits hleft hright hleftHist hrightHist hspace hword
    hbitsRead hbitsValue hleftRead hrightRead hleftLt hrightLt hleftCount hrightCount hleftBound hrightBound
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hpair _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hpair ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightPairFlags.time, LightPairFlags.roundTime, LightBooleanDot.time, LightTrimTest.time, LightSupportMark.time, LightSupportMark.markTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightPairFlags.time, LightPairFlags.roundTime, LightBooleanDot.time, LightTrimTest.time, LightSupportMark.time, LightSupportMark.markTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightPairFlags.time, LightPairFlags.roundTime, LightBooleanDot.time, LightTrimTest.time, LightSupportMark.time, LightSupportMark.markTime] <;> omega)
      on_goal -1 => (rintro value₀ μ₁ ⟨hkeys,hflags,hkept₀⟩; try with_unfolding_none refine Ends.skip ?_))
  have hkeyLt : ∀ i < n*n, LightPairFlags.pairKey n p left right i < p*p := by
    intro i hi
    have hq : i/n < n := (Nat.div_lt_iff_lt_mul hn).mpr hi
    have hr := Nat.mod_lt i hn
    have hl := hleftLt _ hq
    have hh := hrightLt _ hr
    unfold LightPairFlags.pairKey
    nlinarith
  have hs := LightSupportMark.meets (d := d+1) (μ := μ₁)
    (keys := keys) (flags := keys+n*n) (dst := dst) (n := n*n) (p := p*p)
    S.support S.fill (LightPairFlags.pairKey n p left right)
    (LightPairFlags.pairFlag L n cap bits left right leftCount rightCount)
    hw (by omega) (by omega) (by omega) (by omega) (Or.inr hdst) (Or.inr (by omega))
    hkeys hflags hkeyLt h1Word
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hs _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hs ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightPairFlags.time, LightPairFlags.roundTime, LightBooleanDot.time, LightTrimTest.time, LightSupportMark.time, LightSupportMark.markTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightPairFlags.time, LightPairFlags.roundTime, LightBooleanDot.time, LightTrimTest.time, LightSupportMark.time, LightSupportMark.markTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightPairFlags.time, LightPairFlags.roundTime, LightBooleanDot.time, LightTrimTest.time, LightSupportMark.time, LightSupportMark.markTime] <;> omega)
      on_goal -1 => (rintro value₁ μ₂ ⟨hrow,hkept₁⟩; try with_unfolding_none refine Ends.skip ?_))
  refine ⟨hrow,?_⟩
  intro a ⟨ha,hout⟩
  change μ₂ a = μ a
  rw [hkept₁ a hout]
  exact hkept₀ a (Or.inl ha)

def program : Program :=
  [body 1 5,LightPairFlags.body 2 3 4,LightSmallDivide.body,LightBooleanDot.body,
    LightTrimTest.body,LightSupportMark.body 6,fillBody]

def programProcs : Procs program 0 := ⟨1,2,3,4,5,6,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem time_bound (L n p : ℕ) : time L n p ≤ 600*(n*n+1)*(L+n+p*p+1) := by
  have ht := LightPairFlags.time_bound L n
  unfold time LightSupportMark.time LightSupportMark.markTime fillTime
  nlinarith

end ThreeSum.LightLocalCoverRow
end

section
/-! unit: Submission.ThreeSum.LightLocalCoverCandidate (from Submission/Submission/ThreeSum/LightLocalCoverCandidate.lean) -/

/-!
# One complete local candidate: coefficients, bucket counts, and cover row

All data are constructed by fixed benchmark-language procedures. Separate
candidate histograms and coefficient rows are retained, while raw hash and
residue buffers are reusable. The preservation contract supports the outer
exhaustive candidate loop without forgetting previously completed rows.
-/

namespace ThreeSum.LightLocalCoverCandidate

open Light

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

def body (pDecode pHash pRow : ℕ) : Stmt :=
  (Stmt.seq (
  .call pDecode [v 0,v 1,v 2,v 7,v 13] 14 ) (Stmt.seq (
  .call pHash [v 0,v 5,v 8,(Expr.op Op.add (v 8 ) ( v 3)),v 10,v 3,v 7,(Expr.op Op.add (v 7 ) ( v 0)),v 1,v 13] 14 ) (Stmt.seq (
  .call pHash [v 0,v 5,v 9,(Expr.op Op.add (v 9 ) ( v 3)),v 11,v 3,(Expr.op Op.add (v 7 ) ( v 0)),v 7,v 1,v 13] 14 ) (
  .call pRow [v 6,(Expr.op Op.add (v 8 ) ( v 3)),(Expr.op Op.add (v 9 ) ( v 3)),v 10,v 11,v 12,v 3,v 0,v 1,v 4,v 13] 14
))))

def time (L n p index : ℕ) : ℕ := LightWeightDecode.time L index+
  2*LightHashHistogram.time L n p p+LightLocalCoverRow.time L n p+200
def word (L n p cap index : ℕ) : ℕ := LightWeightDecode.word L p index+
  LightHashHistogram.word L p p+LightPairFlags.word L n p cap
def space (work L n p : ℕ) : ℕ :=
  work+2*(n*n)+(2*L+1)+max (L+1) (Nat.log 2 (L*p+1)+2)

def entry (L n p cap : ℕ) (mask : ℕ → ℕ) (bits : ℕ → ℕ → ℕ)
    (w0 w1 : ℕ → ℕ) (r : ℕ) : ℕ :=
  let left := LightHashHistogram.code L p mask w0 w1
  let right := LightHashHistogram.code L p mask w1 w0
  LightSupportMark.bit (LightPairFlags.pairKey n p left right)
    (LightPairFlags.pairFlag L n cap bits left right
      (fun r => LightHistogram.count left r n) (fun r => LightHistogram.count right r n)) r (n*n)

def Preserved (μ ν : ℕ → ℤ) (work coef raw0 raw1 hist0 hist1 dst L n p : ℕ) : Prop :=
  ∀ a, a < work → Outside coef (2*L) a → Outside raw0 (2*n) a → Outside raw1 (2*n) a →
    Outside hist0 p a → Outside hist1 p a → Outside dst (p*p) a → ν a = μ a

structure Procs (P : Program) (pMain : ℕ) where
  pDecode : ℕ
  pHash : ℕ
  pRow : ℕ
  decode : LightWeightDecode.Procs P pDecode
  hash : LightHashHistogram.Procs P pHash
  row : LightLocalCoverRow.Procs P pRow
  main : P[pMain]? = some (body pDecode pHash pRow)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem Procs.meets {pMain : ℕ} (S : Procs P pMain)
    {μ : ℕ → ℤ} {L n p cap index masks bitPtr coef raw0 raw1 hist0 hist1 dst work : ℕ}
    (mask w0 w1 : ℕ → ℕ) (bits : ℕ → ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+L+4 ≤ lim.depth) (hp : 0 < p) (hn : 0 < n)
    (hspace : space work L n p ≤ lim.space)
    (hmasks : masks+n ≤ coef) (hbits : bitPtr+n*L ≤ coef) (hcoef : coef+2*L ≤ raw0)
    (hraw0 : raw0+2*n ≤ raw1) (hraw1 : raw1+2*n ≤ hist0)
    (hhist0 : hist0+p ≤ hist1) (hhist1 : hist1+p ≤ dst) (hdst : dst+p*p ≤ work)
    (hword : (word L n p cap index : ℤ) ≤ lim.word)
    (hmaskRead : ∀ i < n, μ (masks+i) = (mask i : ℤ))
    (hmaskLt : ∀ i < n, mask i < 2^L)
    (hbitsRead : ∀ i < n, ∀ j < L, μ (bitPtr+i*L+j) = (bits i j : ℤ))
    (hbitsValue : ∀ i < n, ∀ j < L, bits i j ≤ 1)
    (hw0 : ∀ i < L, w0 i = WeightEnumeration.digit p (2*L) index (2*i))
    (hw1 : ∀ i < L, w1 i = WeightEnumeration.digit p (2*L) index (2*i+1)) :
    Meets lim P pMain d [L,p,index,n,cap,masks,bitPtr,coef,raw0,raw1,hist0,hist1,dst,work] μ
      (time L n p index)
      (fun _ μ' => LightWeightDecode.Rows μ' coef L p index ∧
        (∀ r < p,
          μ' (hist0+r) = (LightHistogram.count (LightHashHistogram.code L p mask w0 w1) r n : ℤ) ∧
          μ' (hist1+r) = (LightHistogram.count (LightHashHistogram.code L p mask w1 w0) r n : ℤ)) ∧
        (∀ r < p*p, μ' (dst+r) = (entry L n p cap mask bits w0 w1 r : ℤ)) ∧
        Preserved μ μ' work coef raw0 raw1 hist0 hist1 dst L n p) := by
  have hwork : work ≤ lim.space := by unfold space at hspace; omega
  have hdecodeSpace : work+(2*L+1) ≤ lim.space := by unfold space at hspace; omega
  have hhashSpace : LightHashHistogram.space work L p ≤ lim.space := by
    unfold space at hspace
    unfold LightHashHistogram.space
    omega
  have hrowSpace : work+2*(n*n) ≤ lim.space := by unfold space at hspace; omega
  have hbudget (x : ℕ) (hx : x ≤ word L n p cap index) : (x : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr hx).trans hword
  have hdecodeWord := hbudget (LightWeightDecode.word L p index) (by unfold word; omega)
  have hhashWord := hbudget (LightHashHistogram.word L p p) (by unfold word; omega)
  have hrowWord := hbudget (LightPairFlags.word L n p cap) (by unfold word; omega)
  have hindexWord := hbudget index (by unfold word LightWeightDecode.word LightWeightRow.word; omega)
  have hnWord := hbudget n (by unfold word LightPairFlags.word; omega)
  have hLWord := hbudget L (by unfold word LightPairFlags.word; omega)
  have hpWord := hbudget p (by unfold word LightPairFlags.word; omega)
  have hcapWord := hbudget cap (by unfold word LightPairFlags.word; omega)
  have hb0 : ∀ i < L, w0 i ≤ p := by
    intro i hi
    rw [hw0 i hi]
    exact Nat.le_of_lt (WeightEnumeration.digit_lt hp)
  have hb1 : ∀ i < L, w1 i ≤ p := by
    intro i hi
    rw [hw1 i hi]
    exact Nat.le_of_lt (WeightEnumeration.digit_lt hp)
  apply Meets.of_body S.main
  unfold body time
  have hdcall := S.decode.meets (d := d+1) (μ := μ) (L := L) (p := p) (k := index)
    (dst := coef) (work := work) hw (by omega) (by omega) (by omega) hdecodeSpace hdecodeWord
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hdcall _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hdcall ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightWeightDecode.time, LightWeightRow.time, LightRadixDigit.time, LightHashHistogram.time, LightLocalCoverRow.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightWeightDecode.time, LightWeightRow.time, LightRadixDigit.time, LightHashHistogram.time, LightLocalCoverRow.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightWeightDecode.time, LightWeightRow.time, LightRadixDigit.time, LightHashHistogram.time, LightLocalCoverRow.time] <;> omega)
      on_goal -1 => (rintro value₀ μ₁ ⟨hrows,_,hkeep₀⟩; try with_unfolding_none refine Ends.skip ?_))
  have hmask₁ : ∀ i < n, μ₁ (masks+i) = (mask i : ℤ) := by
    intro i hi
    rw [hkeep₀ _ ⟨by omega,Or.inl (by omega)⟩]
    exact hmaskRead i hi
  have hc0 : ∀ i < L, μ₁ (coef+i) = (w0 i : ℤ) := by
    intro i hi
    rw [(hrows i hi).1,hw0 i hi]
  have hc1 : ∀ i < L, μ₁ (coef+L+i) = (w1 i : ℤ) := by
    intro i hi
    rw [(hrows i hi).2,hw1 i hi]
  have hlcall := LightLocalCoverHashHistogram.meets S.hash (d := d+1) (μ := μ₁)
    (L := L) (n := n) (p := p) (U := p) (masks := masks) (raw := raw0) (codes := raw0+n)
    (hist := hist0) (src0 := coef) (src1 := coef+L) (work := work) mask w0 w1
    hw (by omega) hp hhashSpace (by omega) (by omega) (by omega) le_rfl (by omega) (by omega)
    hhashWord hmask₁ hmaskLt hc0 hc1 hb0 hb1
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hlcall _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hlcall ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightWeightDecode.time, LightWeightRow.time, LightRadixDigit.time, LightHashHistogram.time, LightLocalCoverRow.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightWeightDecode.time, LightWeightRow.time, LightRadixDigit.time, LightHashHistogram.time, LightLocalCoverRow.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightWeightDecode.time, LightWeightRow.time, LightRadixDigit.time, LightHashHistogram.time, LightLocalCoverRow.time] <;> omega)
      on_goal -1 => (rintro value₁ μ₂ ⟨hleftCodes,hleftCounts,hkeep₁,hpres₁⟩; try with_unfolding_none refine Ends.skip ?_))
  have hmask₂ : ∀ i < n, μ₂ (masks+i) = (mask i : ℤ) := by
    intro i hi
    rw [hkeep₁ _ (by omega)]
    exact hmask₁ i hi
  have hc0₂ : ∀ i < L, μ₂ (coef+i) = (w0 i : ℤ) := by
    intro i hi
    rw [hkeep₁ _ (by omega)]
    exact hc0 i hi
  have hc1₂ : ∀ i < L, μ₂ (coef+L+i) = (w1 i : ℤ) := by
    intro i hi
    rw [hkeep₁ _ (by omega)]
    exact hc1 i hi
  have hrcall := LightLocalCoverHashHistogram.meets S.hash (d := d+1) (μ := μ₂)
    (L := L) (n := n) (p := p) (U := p) (masks := masks) (raw := raw1) (codes := raw1+n)
    (hist := hist1) (src0 := coef+L) (src1 := coef) (work := work) mask w1 w0
    hw (by omega) hp hhashSpace (by omega) (by omega) (by omega) le_rfl (by omega) (by omega)
    hhashWord hmask₂ hmaskLt hc1₂ hc0₂ hb1 hb0
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hrcall _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hrcall ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightWeightDecode.time, LightWeightRow.time, LightRadixDigit.time, LightHashHistogram.time, LightLocalCoverRow.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightWeightDecode.time, LightWeightRow.time, LightRadixDigit.time, LightHashHistogram.time, LightLocalCoverRow.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightWeightDecode.time, LightWeightRow.time, LightRadixDigit.time, LightHashHistogram.time, LightLocalCoverRow.time] <;> omega)
      on_goal -1 => (rintro value₂ μ₃ ⟨hrightCodes,hrightCounts,hkeep₂,hpres₂⟩; try with_unfolding_none refine Ends.skip ?_))
  have hleftCodes₃ : ∀ i < n, μ₃ (raw0+n+i) = (LightHashHistogram.code L p mask w0 w1 i : ℤ) := by
    intro i hi
    rw [hkeep₂ _ (by omega)]
    exact hleftCodes i hi
  have hleftCounts₃ : ∀ r < p,
      μ₃ (hist0+r) = (LightHistogram.count (LightHashHistogram.code L p mask w0 w1) r n : ℤ) := by
    intro r hr
    rw [hpres₂ _ (by omega) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl (by omega))]
    exact hleftCounts r hr
  have hbits₃ : ∀ i < n, ∀ j < L, μ₃ (bitPtr+i*L+j) = (bits i j : ℤ) := by
    intro i hi j hj
    have hm := Nat.mul_le_mul_right L (show i+1 ≤ n by omega)
    have ha : bitPtr+i*L+j < coef := by nlinarith
    rw [hkeep₂ _ (by omega),hkeep₁ _ (by omega),hkeep₀ _ ⟨by omega,Or.inl ha⟩]
    exact hbitsRead i hi j hj
  have hrowcall := S.row.meets (d := d+1) (μ := μ₃) (bitPtr := bitPtr)
    (leftPtr := raw0+n) (rightPtr := raw1+n) (leftHist := hist0) (rightHist := hist1)
    (dst := dst) (n := n) (L := L) (p := p) (cap := cap) (keys := work)
    bits (LightHashHistogram.code L p mask w0 w1) (LightHashHistogram.code L p mask w1 w0)
    (fun r => LightHistogram.count (LightHashHistogram.code L p mask w0 w1) r n)
    (fun r => LightHistogram.count (LightHashHistogram.code L p mask w1 w0) r n)
    hw (by omega) hn hp (by omega) (by omega) (by omega) (by omega) (by omega) hdst hrowSpace hrowWord
    hbits₃ hbitsValue hleftCodes₃ hrightCodes
    (fun _ _ => LightResidues.residue_lt hp 1 _) (fun _ _ => LightResidues.residue_lt hp 1 _)
    hleftCounts₃ hrightCounts (fun r _ => LightHistogram.count_le _ r n)
    (fun r _ => LightHistogram.count_le _ r n)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hrowcall _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hrowcall ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightWeightDecode.time, LightWeightRow.time, LightRadixDigit.time, LightHashHistogram.time, LightLocalCoverRow.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightWeightDecode.time, LightWeightRow.time, LightRadixDigit.time, LightHashHistogram.time, LightLocalCoverRow.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightWeightDecode.time, LightWeightRow.time, LightRadixDigit.time, LightHashHistogram.time, LightLocalCoverRow.time] <;> omega)
      on_goal -1 => (rintro value₃ μ₄ ⟨hout,hkeep₃⟩; try with_unfolding_none refine Ends.skip ?_))
  refine ⟨?_,?_,hout,?_⟩
  · intro i hi
    constructor
    · change μ₄ (coef+i) = _
      rw [hkeep₃ _ ⟨by omega,Or.inl (by omega)⟩,hkeep₂ _ (by omega),hkeep₁ _ (by omega)]
      exact (hrows i hi).1
    · change μ₄ (coef+L+i) = _
      rw [hkeep₃ _ ⟨by omega,Or.inl (by omega)⟩,hkeep₂ _ (by omega),hkeep₁ _ (by omega)]
      exact (hrows i hi).2
  · intro r hr
    constructor
    · change μ₄ (hist0+r) = _
      rw [hkeep₃ _ ⟨by omega,Or.inl (by omega)⟩]
      exact hleftCounts₃ r hr
    · change μ₄ (hist1+r) = _
      rw [hkeep₃ _ ⟨by omega,Or.inl (by omega)⟩]
      exact hrightCounts r hr
  · intro a ha hc hr0 hr1 hh0 hh1 hd
    change μ₄ a = μ a
    rw [hkeep₃ a ⟨ha,hd⟩,hpres₂ a ha (by omega) (by omega) hh1,
      hpres₁ a ha (by omega) (by omega) hh0]
    exact hkeep₀ a ⟨ha,hc⟩

def program : Program :=
  [body 1 6 13,LightWeightDecode.body 2 3,powTableBody,LightWeightRow.body 4,
    LightRadixDigit.body 5,LightSmallDivide.body,LightHashHistogram.body 7 9 11,
    LightMaskHashes.body 2 8,LightOneHot.body 8,LightResidues.residuesBody 10,
    emodBody,LightHistogram.histogramBody 12,fillBody,LightLocalCoverRow.body 14 17,
    LightPairFlags.body 5 15 16,LightBooleanDot.body,LightTrimTest.body,LightSupportMark.body 12]

def programProcs : Procs program 0 :=
  ⟨1,6,13,⟨2,3,4,5,rfl,rfl,rfl,rfl,rfl⟩,
    ⟨7,2,8,9,10,11,12,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    ⟨14,5,15,16,17,12,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩

end ThreeSum.LightLocalCoverCandidate
end

section
/-! unit: Submission.ThreeSum.LightLocalCoverMatrix (from Submission/Submission/ThreeSum/LightLocalCoverMatrix.lean) -/

/-!
# Constructing every candidate coefficient, histogram, and cover-matrix row

One literal loop visits the radix candidates in increasing index order.
Temporary raw/residue buffers are reused. All candidate coefficient rows,
both histogram tables, and all Boolean matrix rows remain in memory.
-/

namespace ThreeSum.LightLocalCoverMatrix

open Light

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

def body (pCandidate : ℕ) : Stmt :=
  (Stmt.seq (
  .set 16 ((Expr.op Op.mul (v 1 ) ( v 1))) ) (
  .for 14 (v 2) (
    .call pCandidate [v 0,v 1,v 14,v 3,v 4,v 5,v 6,
      (Expr.op Op.add (
      v 7 ) ( (Expr.op Op.mul (v 14 ) ( ((Expr.op Op.mul (k 2 ) ( v 0))))))),v 8,v 9,
      (Expr.op Op.add (
      v 10 ) ( (Expr.op Op.mul (v 14 ) ( v 1)))),(Expr.op Op.add (v 11 ) ( (Expr.op Op.mul (v 14 ) ( v 1)))),(Expr.op Op.add (v 12 ) ( (Expr.op Op.mul (v 14 ) ( v 16)))),v 13] 15)
))

def time (L n p N : ℕ) : ℕ := N*(LightLocalCoverCandidate.time L n p N+200)+30

def Tables (μ : ℕ → ℤ) (L n p cap maps hist0 hist1 dst : ℕ)
    (mask : ℕ → ℕ) (bits : ℕ → ℕ → ℕ) (w0 w1 : ℕ → ℕ → ℕ) (N : ℕ) : Prop :=
  ∀ j < N,
    LightWeightDecode.Rows μ (maps+j*(2*L)) L p j ∧
    (∀ r < p,
      μ (hist0+j*p+r) = (LightHistogram.count (LightHashHistogram.code L p mask (w0 j) (w1 j)) r n : ℤ) ∧
      μ (hist1+j*p+r) = (LightHistogram.count (LightHashHistogram.code L p mask (w1 j) (w0 j)) r n : ℤ)) ∧
    (∀ r < p*p, μ (dst+j*(p*p)+r) = (LightLocalCoverCandidate.entry L n p cap mask bits (w0 j) (w1 j) r : ℤ))

def Inv (μ : ℕ → ℤ) (L n p cap N masks bitPtr maps raw0 raw1 hist0 hist1 dst work : ℕ)
    (mask : ℕ → ℕ) (bits : ℕ → ℕ → ℕ) (w0 w1 : ℕ → ℕ → ℕ) (i : ℕ) (σ : State) : Prop :=
  ∃ (r : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame [L,p,N,n,cap,masks,bitPtr,maps,raw0,raw1,hist0,hist1,dst,work,i,r,p*p],μ'⟩ ∧
    Tables μ' L n p cap maps hist0 hist1 dst mask bits w0 w1 i ∧ Kept μ μ' maps

structure Procs (P : Program) (pMain : ℕ) where
  pCandidate : ℕ
  candidate : LightLocalCoverCandidate.Procs P pCandidate
  main : P[pMain]? = some (body pCandidate)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem Procs.meets {pMain : ℕ} (S : Procs P pMain)
    {μ : ℕ → ℤ} {L n p cap N masks bitPtr maps raw0 raw1 hist0 hist1 dst work : ℕ}
    (mask : ℕ → ℕ) (bits : ℕ → ℕ → ℕ) (w0 w1 : ℕ → ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+L+5 ≤ lim.depth) (hp : 0 < p) (hn : 0 < n)
    (hspace : LightLocalCoverCandidate.space work L n p ≤ lim.space)
    (hmasks : masks+n ≤ maps) (hbits : bitPtr+n*L ≤ maps) (hmaps : maps+N*(2*L) ≤ raw0)
    (hraw0 : raw0+2*n ≤ raw1) (hraw1 : raw1+2*n ≤ hist0)
    (hhist0 : hist0+N*p ≤ hist1) (hhist1 : hist1+N*p ≤ dst) (hdst : dst+N*(p*p) ≤ work)
    (hword : (LightLocalCoverCandidate.word L n p cap N : ℤ) ≤ lim.word)
    (hmaskRead : ∀ i < n, μ (masks+i) = (mask i : ℤ))
    (hmaskLt : ∀ i < n, mask i < 2^L)
    (hbitsRead : ∀ i < n, ∀ j < L, μ (bitPtr+i*L+j) = (bits i j : ℤ))
    (hbitsValue : ∀ i < n, ∀ j < L, bits i j ≤ 1)
    (hw0 : ∀ j < N, ∀ i < L, w0 j i = WeightEnumeration.digit p (2*L) j (2*i))
    (hw1 : ∀ j < N, ∀ i < L, w1 j i = WeightEnumeration.digit p (2*L) j (2*i+1)) :
    Meets lim P pMain d [L,p,N,n,cap,masks,bitPtr,maps,raw0,raw1,hist0,hist1,dst,work] μ (time L n p N)
      (fun _ μ' => Tables μ' L n p cap maps hist0 hist1 dst mask bits w0 w1 N ∧ Kept μ μ' maps) := by
  have hwork : work ≤ lim.space := by unfold LightLocalCoverCandidate.space at hspace; omega
  have hbudget (x : ℕ) (hx : x ≤ LightLocalCoverCandidate.word L n p cap N) : (x : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr hx).trans hword
  have hNWord := hbudget N (by
    unfold LightLocalCoverCandidate.word LightWeightDecode.word LightWeightRow.word
    omega)
  have hnWord := hbudget n (by unfold LightLocalCoverCandidate.word LightPairFlags.word; omega)
  have hpWord := hbudget p (by unfold LightLocalCoverCandidate.word LightPairFlags.word; omega)
  have hLWord := hbudget L (by unfold LightLocalCoverCandidate.word LightPairFlags.word; omega)
  have hcapWord := hbudget cap (by unfold LightLocalCoverCandidate.word LightPairFlags.word; omega)
  have hWWord := hbudget (2*L) (by
    unfold LightLocalCoverCandidate.word LightWeightDecode.word LightWeightRow.word
    omega)
  have h2Word := hbudget 2 (by unfold LightLocalCoverCandidate.word LightPairFlags.word; omega)
  have hWWordZ : (2 : ℤ)*L ≤ lim.word := by exact_mod_cast hWWord
  have hp2Word := hbudget (p*p) (by unfold LightLocalCoverCandidate.word LightPairFlags.word; omega)
  have hp2WordZ : (p : ℤ)*p ≤ lim.word := by exact_mod_cast hp2Word
  apply Meets.of_body S.main
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (p*p : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightLocalCoverCandidate.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightLocalCoverCandidate.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightLocalCoverCandidate.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine Ends.for (Inv μ L n p cap N masks bitPtr maps raw0 raw1 hist0 hist1 dst work mask bits w0 w1)
    N (LightLocalCoverCandidate.time L n p N+192) ?_ ?_ ?_ ?_
    (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightLocalCoverCandidate.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightLocalCoverCandidate.time] <;> first | omega | (ring_nf; omega))))
  · refine ⟨0,μ,?_,?_,fun _ _ => rfl⟩
    · simp [update_frame_setLocal]
    · intro j hj; omega
  · rintro i _ hi _ ⟨r,μ',rfl,written,kept⟩
    have himaps := Nat.mul_le_mul_right (2*L) (show i+1 ≤ N by omega)
    have hihist := Nat.mul_le_mul_right p (show i+1 ≤ N by omega)
    have himatrix := Nat.mul_le_mul_right (p*p) (show i+1 ≤ N by omega)
    simp only [Nat.add_mul,one_mul] at himaps hihist himatrix
    have hcoef : maps+i*(2*L)+2*L ≤ raw0 := by omega
    have hlhist : hist0+i*p+p ≤ hist1+i*p := by omega
    have hrhist : hist1+i*p+p ≤ dst+i*(p*p) := by omega
    have hrow : dst+i*(p*p)+p*p ≤ work := by omega
    have hmulCoef : ((i*(2*L) : ℕ) : ℤ) ≤ lim.word :=
      (Int.ofNat_le.mpr (by omega : i*(2*L) ≤ lim.space)).trans hw
    have hmulHist : ((i*p : ℕ) : ℤ) ≤ lim.word :=
      (Int.ofNat_le.mpr (by omega : i*p ≤ lim.space)).trans hw
    have hmulMatrix : ((i*(p*p) : ℕ) : ℤ) ≤ lim.word :=
      (Int.ofNat_le.mpr (by omega : i*(p*p) ≤ lim.space)).trans hw
    have hcoefAddr : ((maps : ℤ)+(i : ℤ)*(2*(L : ℤ))).toNat = maps+i*(2*L) := by
      norm_cast
    have hlhistAddr : ((hist0 : ℤ)+(i : ℤ)*p).toNat = hist0+i*p := by norm_cast
    have hrhistAddr : ((hist1 : ℤ)+(i : ℤ)*p).toNat = hist1+i*p := by norm_cast
    have hmatrixAddr : ((dst : ℤ)+(i : ℤ)*((p : ℤ)*p)).toNat = dst+i*(p*p) := by norm_cast
    have hmask' : ∀ j < n, μ' (masks+j) = (mask j : ℤ) := by
      intro j hj
      rw [kept _ (by omega)]
      exact hmaskRead j hj
    have hbits' : ∀ a < n, ∀ j < L, μ' (bitPtr+a*L+j) = (bits a j : ℤ) := by
      intro a ha j hj
      have hm := Nat.mul_le_mul_right L (show a+1 ≤ n by omega)
      simp only [Nat.add_mul,one_mul] at hm
      have hab : bitPtr+a*L+j < maps := by omega
      rw [kept _ hab]
      exact hbitsRead a ha j hj
    have hword' : (LightLocalCoverCandidate.word L n p cap i : ℤ) ≤ lim.word := by
      apply hbudget
      unfold LightLocalCoverCandidate.word LightWeightDecode.word LightWeightRow.word
      omega
    have htime' : LightLocalCoverCandidate.time L n p i ≤ LightLocalCoverCandidate.time L n p N := by
      unfold LightLocalCoverCandidate.time LightWeightDecode.time LightWeightRow.time LightRadixDigit.time
      gcongr
    have hcall := S.candidate.meets (d := d+1) (μ := μ') (L := L) (n := n) (p := p) (cap := cap)
      (index := i) (masks := masks) (bitPtr := bitPtr) (coef := maps+i*(2*L))
      (raw0 := raw0) (raw1 := raw1) (hist0 := hist0+i*p) (hist1 := hist1+i*p)
      (dst := dst+i*(p*p)) (work := work) mask (w0 i) (w1 i) bits
      hw (by omega) hp hn hspace (by omega) (by omega) hcoef hraw0 (by omega) hlhist hrhist hrow
      hword' hmask' hmaskLt hbits' hbitsValue (hw0 i hi) (hw1 i hi)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((hcall.mono_time htime') _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (hcall.mono_time htime') ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hcoefAddr, hlhistAddr, hrhistAddr, hmatrixAddr, LightLocalCoverCandidate.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hcoefAddr, hlhistAddr, hrhistAddr, hmatrixAddr, LightLocalCoverCandidate.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hcoefAddr, hlhistAddr, hrhistAddr, hmatrixAddr, LightLocalCoverCandidate.time] <;> omega)
      on_goal -1 => (rintro value μ₁ ⟨hcoeffs,hcounts,hentry,hpres⟩; try with_unfolding_none refine Ends.skip ?_))
    have hprevCoef : ∀ j < i, ∀ a < 2*L,
        μ₁ (maps+j*(2*L)+a) = μ' (maps+j*(2*L)+a) := by
      intro j hj a ha
      have hjm := Nat.mul_le_mul_right (2*L) (show j+1 ≤ i by omega)
      simp only [Nat.add_mul,one_mul] at hjm
      have hbefore : maps+j*(2*L)+a < maps+i*(2*L) := by omega
      exact hpres _ (by omega) (Or.inl hbefore) (Or.inl (by omega)) (Or.inl (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    have hprevLeft : ∀ j < i, ∀ a < p,
        μ₁ (hist0+j*p+a) = μ' (hist0+j*p+a) := by
      intro j hj a ha
      have hjm := Nat.mul_le_mul_right p (show j+1 ≤ i by omega)
      simp only [Nat.add_mul,one_mul] at hjm
      have hbefore : hist0+j*p+a < hist0+i*p := by omega
      have hbound : hist0+j*p+a < hist1 := by omega
      exact hpres _ (by omega) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))
        (Or.inl hbefore) (Or.inl (by omega)) (Or.inl (by omega))
    have hprevRight : ∀ j < i, ∀ a < p,
        μ₁ (hist1+j*p+a) = μ' (hist1+j*p+a) := by
      intro j hj a ha
      have hjm := Nat.mul_le_mul_right p (show j+1 ≤ i by omega)
      simp only [Nat.add_mul,one_mul] at hjm
      have hbefore : hist1+j*p+a < hist1+i*p := by omega
      have hbound : hist1+j*p+a < dst := by omega
      have hleft : hist0+i*p+p ≤ hist1 := by omega
      exact hpres _ (by omega) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))
        (Or.inr (by omega)) (Or.inl hbefore) (Or.inl (by omega))
    have hprevMatrix : ∀ j < i, ∀ a < p*p,
        μ₁ (dst+j*(p*p)+a) = μ' (dst+j*(p*p)+a) := by
      intro j hj a ha
      have hjm := Nat.mul_le_mul_right (p*p) (show j+1 ≤ i by omega)
      simp only [Nat.add_mul,one_mul] at hjm
      have hbefore : dst+j*(p*p)+a < dst+i*(p*p) := by omega
      have hleft : hist0+i*p+p ≤ hist1 := by omega
      have hright : hist1+i*p+p ≤ dst := by omega
      exact hpres _ (by omega) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))
        (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl hbefore)
    refine ⟨by simp,value,μ₁,by simp [update_frame_setLocal],?_,?_⟩
    · intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · obtain ⟨hc,hh,he⟩ := written j hj
        refine ⟨?_,?_,?_⟩
        · intro a ha
          constructor
          · rw [hprevCoef j hj a (by omega)]
            exact (hc a ha).1
          · have ha' : L+a < 2*L := by omega
            have hkeep := hprevCoef j hj (L+a) ha'
            rw [← Nat.add_assoc] at hkeep
            rw [hkeep]
            exact (hc a ha).2
        · intro a ha
          rw [hprevLeft j hj a ha,hprevRight j hj a ha]
          exact hh a ha
        · intro a ha
          rw [hprevMatrix j hj a ha]
          exact he a ha
      · exact ⟨hcoeffs,hcounts,hentry⟩
    · intro a ha
      rw [hpres a (by omega) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]
      exact kept a ha
  · rintro _ _ ⟨r,μ',rfl,written,kept⟩
    exact ⟨written,kept⟩
  · rintro i _ _ _ ⟨r,μ',rfl,_,_⟩
    ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)

def program : Program :=
  [body 1,LightLocalCoverCandidate.body 2 7 14,LightWeightDecode.body 3 4,powTableBody,
    LightWeightRow.body 5,LightRadixDigit.body 6,LightSmallDivide.body,
    LightHashHistogram.body 8 10 12,LightMaskHashes.body 3 9,LightOneHot.body 9,
    LightResidues.residuesBody 11,emodBody,LightHistogram.histogramBody 13,fillBody,
    LightLocalCoverRow.body 15 18,LightPairFlags.body 6 16 17,LightBooleanDot.body,
    LightTrimTest.body,LightSupportMark.body 13]

def programProcs : Procs program 0 :=
  ⟨1,⟨2,7,14,⟨3,4,5,6,rfl,rfl,rfl,rfl,rfl⟩,
    ⟨8,3,9,10,11,12,13,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    ⟨15,6,16,17,18,13,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩,rfl⟩

end ThreeSum.LightLocalCoverMatrix
end


