-- Prove2me | Definitions.hex_68.hex_78.Def_WSubmissionThreeSumLightSourcePreparation
-- name    : WSubmissionThreeSumLightSourcePreparation
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T17:02:00.418535+00:00
-- url     : https://prove2.me/theorems/6878081e-a2c6-5245-b62d-f345e892c151
-- title:
--   W module Submission.ThreeSum.LightSourcePreparation
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_d2.hex_c3.Def_WSubmissionThreeSumLightBlockSourceHashes
import Definitions.hex_b7.hex_10.Def_WSubmissionThreeSumLightSourceFlagArray
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Actual endpoint and independent-flag preparation from stored selected maps

The host constructs radix coefficient rows, both raw endpoint arrays, and
both independent trim-flag arrays. All four arrays are retained for the
original-input histogram/source-stage constructors.
-/

namespace ThreeSum.LightSourcePreparation

open Light BlockCoefficientRows

set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

/-- Arguments: J, L, required row size, local prime, cap; occurrence/maps/
candidate/table pointers; mask array/count; coefficient rows, raw arrays,
paired flag arrays, and reusable scratch. -/
def body (pHashes pFlags : ℕ) : Stmt :=
  .call pHashes [v 0,v 1,v 3,v 5,v 6,v 12,v 13,v 10,v 14,v 15,v 11,v 19] 20 ;;
  .call pFlags [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 16,v 17,v 18,v 19] 20

def time (n J L U : ℕ) : ℕ :=
  LightBlockSourceHashes.time J L n+LightSourceFlagArray.time n J L U+200

def word (J L p U V cap : ℕ) : ℕ :=
  LightBlockSourceHashes.word J L p U+LightSourceMaskFlags.word J L p U V cap

def space (work J L U : ℕ) : ℕ :=
  max (LightBlockSourceHashes.space work J L) (LightSourceMaskFlags.space work J L U)

structure Procs (P : Program) (pMain : ℕ) where
  pHashes : ℕ
  pFlags : ℕ
  hashes : LightBlockSourceHashes.Procs P pHashes
  flags : LightSourceFlagArray.Procs P pFlags
  main : P[pMain]? = some (body pHashes pFlags)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem Procs.meets {pMain : ℕ} (C : Procs P pMain)
    {μ : ℕ → ℤ} {J L h p cap occ maps candidates histL histR masks n coeff0 coeff1 rawLeft rawRight flags
      bitBase rowOut work U V M K : ℕ}
    (sel candidate mask : ℕ → ℕ) (w0 w1 leftCount rightCount : ℕ → ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+J*L+5 ≤ lim.depth)
    (hp : 0 < p) (hh : h ≤ L)
    (hocc : occ+J ≤ coeff0) (hmaps : maps+2*L*M ≤ coeff0)
    (hcandidates : candidates+M ≤ coeff0)
    (hleft : histL+K*p ≤ coeff0) (hright : histR+K*p ≤ coeff0)
    (hmasks : masks+n ≤ coeff0) (hc0 : coeff0+J*L ≤ coeff1)
    (hc1 : coeff1+J*L ≤ rawLeft) (hrawLeft : rawLeft+n ≤ rawRight)
    (hrawRight : rawRight+n ≤ flags) (hflags : flags+2*n+2 ≤ bitBase)
    (hbits : bitBase+J*L ≤ rowOut) (hrowOut : rowOut+2 ≤ work)
    (hspace : space work J L U ≤ lim.space)
    (hword : (word J L p U V cap : ℤ) ≤ lim.word)
    (hsel : ∀ j < J, sel j < M) (hcandidate : ∀ s < M, candidate s < K)
    (hoccRead : ∀ j < J, μ (occ+j) = (sel j : ℤ))
    (hcandidateRead : ∀ s < M, μ (candidates+s) = (candidate s : ℤ))
    (hread0 : ∀ s < M, ∀ a < L, μ (maps+2*L*s+a) = (w0 s a : ℤ))
    (hread1 : ∀ s < M, ∀ a < L, μ (maps+2*L*s+L+a) = (w1 s a : ℤ))
    (hbound0 : ∀ s < M, ∀ a < L, w0 s a ≤ U)
    (hbound1 : ∀ s < M, ∀ a < L, w1 s a ≤ U)
    (hcountL : ∀ k < K, ∀ r < p, μ (histL+k*p+r) = (leftCount k r : ℤ))
    (hcountR : ∀ k < K, ∀ r < p, μ (histR+k*p+r) = (rightCount k r : ℤ))
    (hcountBoundL : ∀ k < K, ∀ r < p, leftCount k r ≤ V)
    (hcountBoundR : ∀ k < K, ∀ r < p, rightCount k r ≤ V)
    (hmaskRead : ∀ i < n, μ (masks+i) = (mask i : ℤ))
    (hmaskBound : ∀ i < n, mask i < 2^(J*L)) :
    Meets lim P pMain d
      [J,L,h,p,cap,occ,maps,candidates,histL,histR,masks,n,coeff0,coeff1,rawLeft,rawRight,
        flags,bitBase,rowOut,work]
      μ (time n J L U) (fun _ ν =>
        (∀ i < n, ν (rawLeft+i) =
          (OneHotMask.eval (flat J L p sel w0) (flat J L p sel w1) (J*L) (mask i) : ℤ)) ∧
        (∀ i < n, ν (rawRight+i) =
          (OneHotMask.eval (flat J L p sel w1) (flat J L p sel w0) (J*L) (mask i) : ℤ)) ∧
        (∀ i < n, ν (flags+i) =
          (LightSourceFlagArray.flag J L h p cap sel candidate w0 w1 leftCount (mask i) : ℤ)) ∧
        (∀ i < n, ν (flags+n+i) =
          (LightSourceFlagArray.flag J L h p cap sel candidate w1 w0 rightCount (mask i) : ℤ)) ∧
        Kept μ ν coeff0) := by
  have hsHash : LightBlockSourceHashes.space work J L ≤ lim.space :=
    (le_max_left _ _).trans hspace
  have hsFlag : LightSourceMaskFlags.space work J L U ≤ lim.space :=
    (le_max_right _ _).trans hspace
  have hwHash : (LightBlockSourceHashes.word J L p U : ℤ) ≤ lim.word := by
    have hh : LightBlockSourceHashes.word J L p U ≤ word J L p U V cap := by unfold word; omega
    exact (Int.ofNat_le.mpr hh).trans hword
  have hwFlag : (LightSourceMaskFlags.word J L p U V cap : ℤ) ≤ lim.word := by
    have hh : LightSourceMaskFlags.word J L p U V cap ≤ word J L p U V cap := by unfold word; omega
    exact (Int.ofNat_le.mpr hh).trans hword
  apply Meets.of_body C.main
  unfold body time
  have hhash := C.hashes.meets (d := d+1) (μ := μ) (J := J) (L := L) (p := p)
    (occ := occ) (maps := maps) (coeff0 := coeff0) (coeff1 := coeff1) (masks := masks)
    (rawLeft := rawLeft) (rawRight := rawRight) (n := n) (work := work) (U := U) (M := M)
    sel mask w0 w1 hw hp (by omega) hsHash hocc hmaps hmasks hc0 hc1 hrawLeft (by omega)
    hwHash hsel hoccRead hread0 hread1 hbound0 hbound1 hmaskRead hmaskBound
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hhash _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hhash) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightBlockSourceHashes.time,LightBlockCoefficients.time, LightBlockCoefficients.roundTime,LightMaskHashes.time,LightOneHot.time,LightScaleArray.time, LightSourceFlagArray.time,LightSourceMaskFlags.time,LightMaskBits.time, LightSourceTrim.time,LightSourceRowFlag.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightBlockSourceHashes.time,LightBlockCoefficients.time, LightBlockCoefficients.roundTime,LightMaskHashes.time,LightOneHot.time,LightScaleArray.time, LightSourceFlagArray.time,LightSourceMaskFlags.time,LightMaskBits.time, LightSourceTrim.time,LightSourceRowFlag.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightBlockSourceHashes.time,LightBlockCoefficients.time, LightBlockCoefficients.roundTime,LightMaskHashes.time,LightOneHot.time,LightScaleArray.time, LightSourceFlagArray.time,LightSourceMaskFlags.time,LightMaskBits.time, LightSourceTrim.time,LightSourceRowFlag.time] <;> omega)
    on_goal -1 => (rintro r ν₁ ⟨rawL,rawR,rows,kept₁⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have hocc' : ∀ j < J, ν₁ (occ+j) = (sel j : ℤ) := by
    intro j hj
    exact (kept₁ _ (by omega)).trans (hoccRead j hj)
  have hcan' : ∀ s < M, ν₁ (candidates+s) = (candidate s : ℤ) := by
    intro s hs
    exact (kept₁ _ (by omega)).trans (hcandidateRead s hs)
  have hread0' : ∀ s < M, ∀ a < L, ν₁ (maps+2*L*s+a) = (w0 s a : ℤ) := by
    intro s hs a ha
    have he := Nat.mul_le_mul_left (2*L) (show s+1 ≤ M by omega)
    exact (kept₁ _ (by nlinarith)).trans (hread0 s hs a ha)
  have hread1' : ∀ s < M, ∀ a < L, ν₁ (maps+2*L*s+L+a) = (w1 s a : ℤ) := by
    intro s hs a ha
    have he := Nat.mul_le_mul_left (2*L) (show s+1 ≤ M by omega)
    exact (kept₁ _ (by nlinarith)).trans (hread1 s hs a ha)
  have hcountL' : ∀ k < K, ∀ r < p, ν₁ (histL+k*p+r) = (leftCount k r : ℤ) := by
    intro k hk r hr
    have he := Nat.mul_le_mul_right p (show k+1 ≤ K by omega)
    exact (kept₁ _ (by nlinarith)).trans (hcountL k hk r hr)
  have hcountR' : ∀ k < K, ∀ r < p, ν₁ (histR+k*p+r) = (rightCount k r : ℤ) := by
    intro k hk r hr
    have he := Nat.mul_le_mul_right p (show k+1 ≤ K by omega)
    exact (kept₁ _ (by nlinarith)).trans (hcountR k hk r hr)
  have hmask' : ∀ i < n, ν₁ (masks+i) = (mask i : ℤ) := by
    intro i hi
    exact (kept₁ _ (by omega)).trans (hmaskRead i hi)
  have hf := C.flags.meets (d := d+1) (μ := ν₁) (J := J) (L := L) (h := h) (p := p)
    (cap := cap) (occ := occ) (maps := maps) (candidates := candidates)
    (histL := histL) (histR := histR) (masks := masks) (n := n) (dst := flags)
    (bitBase := bitBase) (rowOut := rowOut) (work := work) (U := U) (V := V) (M := M) (K := K)
    sel candidate mask w0 w1 leftCount rightCount hw (by omega) hp hh
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hflags hbits hrowOut hsFlag hwFlag hsel hcandidate hocc' hcan' hread0' hread1'
    hbound0 hbound1 hcountL' hcountR' hcountBoundL hcountBoundR hmask' hmaskBound
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hf _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hf) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightBlockSourceHashes.time,LightBlockCoefficients.time, LightBlockCoefficients.roundTime,LightMaskHashes.time,LightOneHot.time,LightScaleArray.time, LightSourceFlagArray.time,LightSourceMaskFlags.time,LightMaskBits.time, LightSourceTrim.time,LightSourceRowFlag.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightBlockSourceHashes.time,LightBlockCoefficients.time, LightBlockCoefficients.roundTime,LightMaskHashes.time,LightOneHot.time,LightScaleArray.time, LightSourceFlagArray.time,LightSourceMaskFlags.time,LightMaskBits.time, LightSourceTrim.time,LightSourceRowFlag.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightBlockSourceHashes.time,LightBlockCoefficients.time, LightBlockCoefficients.roundTime,LightMaskHashes.time,LightOneHot.time,LightScaleArray.time, LightSourceFlagArray.time,LightSourceMaskFlags.time,LightMaskBits.time, LightSourceTrim.time,LightSourceRowFlag.time] <;> omega)
    on_goal -1 => (rintro r ν₂ ⟨leftFlags,rightFlags,kept₂⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  refine ⟨?_,?_,leftFlags,rightFlags,?_⟩
  · intro i hi
    exact (kept₂ _ ⟨by omega,Or.inl (by omega)⟩).trans (rawL i hi)
  · intro i hi
    exact (kept₂ _ ⟨by omega,Or.inl (by omega)⟩).trans (rawR i hi)
  · intro a ha
    exact (kept₂ a ⟨by omega,Or.inl (by omega)⟩).trans (kept₁ a ha)

def program : Program :=
  [body 1 7,LightBlockSourceHashes.body 2 5,LightBlockCoefficients.body 3 4,
    powTableBody,LightScaleArray.body,LightMaskHashes.body 3 6,LightOneHot.body 6,
    LightSourceFlagArray.body 8,LightSourceMaskFlags.body 9 12,
    LightMaskBits.body 10 11,powTableBody,LightMaskErase.body 11,
    LightSourceTrim.body 13,LightSourceRowFlag.body 14 15 16,LightSourceRowScan.body,
    emodBody,LightSourceFlagTest.body]

def programProcs : Procs program 0 :=
  ⟨1,7,⟨2,3,4,5,6,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    ⟨8,⟨9,10,11,12,rfl,rfl,rfl,⟨13,14,15,16,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩

theorem time_bound (n J L U : ℕ) :
    time n J L U ≤ 300*(J+1)*(L+1)+600*(J*L+1)*(n+1)+
      n*(300*(J*L+1)^2+J*(150*L+464*(Nat.log 2 (L*U+1)+1)+250)+400)+410 := by
  have hh := LightBlockSourceHashes.time_bound J L n
  have hf := LightSourceFlagArray.time_bound n J L U
  unfold time
  omega

end ThreeSum.LightSourcePreparation
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


