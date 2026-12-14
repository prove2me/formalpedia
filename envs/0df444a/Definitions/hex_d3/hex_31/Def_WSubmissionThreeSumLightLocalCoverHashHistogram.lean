-- Prove2me | Definitions.hex_d3.hex_31.Def_WSubmissionThreeSumLightLocalCoverHashHistogram
-- name    : WSubmissionThreeSumLightLocalCoverHashHistogram
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T16:00:50.028947+00:00
-- url     : https://prove2.me/theorems/d331d650-7b5c-5dc5-ab7e-a4b78852830c
-- title:
--   W module Submission.ThreeSum.LightLocalCoverHashHistogram
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_ec.hex_b7.Def_WSubmissionThreeSumLightHashHistogram
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
import Definitions.hex_8d.hex_b2.Def_WSubmissionThreeSumApspLangLibSeg
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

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
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hh _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hh) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskHashes.time,LightOneHot.time,LightResidues.residuesTime, LightResidues.residueBudget,LightHistogram.histogramTime,LightHistogram.countTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightMaskHashes.time,LightOneHot.time,LightResidues.residuesTime, LightResidues.residueBudget,LightHistogram.histogramTime,LightHistogram.countTime] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightMaskHashes.time,LightOneHot.time,LightResidues.residuesTime, LightResidues.residueBudget,LightHistogram.histogramTime,LightHistogram.countTime] <;> omega)
    on_goal -1 => (rintro value₀ μ₁ ⟨rawValues,_,kept₁⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have hrawBound : ∀ i < n, |μ₁ (raw+i)| ≤ ((L*U : ℕ) : ℤ) := by
    intro i hi
    rw [rawValues i hi,abs_of_nonneg (Int.natCast_nonneg _)]
    exact Int.ofNat_le.mpr (OneHotMask.eval_le (m := mask i) hbound0 hbound1)
  have hr := LightResidues.residues_meets (d := d+1) (μ := μ₁)
    (src := raw) (dst := codes) (n := n) (p := p) (work := work) (U := L*U) (c := 1)
    S.residues S.emod hw (by omega) hp (by omega) (by omega) hsmod (Or.inl hraw)
    (by norm_num) hmodWord hrawBound
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hr _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hr) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskHashes.time,LightOneHot.time,LightResidues.residuesTime, LightResidues.residueBudget,LightHistogram.histogramTime,LightHistogram.countTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightMaskHashes.time,LightOneHot.time,LightResidues.residuesTime, LightResidues.residueBudget,LightHistogram.histogramTime,LightHistogram.countTime] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightMaskHashes.time,LightOneHot.time,LightResidues.residuesTime, LightResidues.residueBudget,LightHistogram.histogramTime,LightHistogram.countTime] <;> omega)
    on_goal -1 => (rintro value₁ μ₂ ⟨residueValues,kept₂⟩ <;> try with_unfolding_none refine Ends.skip ?_))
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
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hh _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hh) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskHashes.time,LightOneHot.time,LightResidues.residuesTime, LightResidues.residueBudget,LightHistogram.histogramTime,LightHistogram.countTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightMaskHashes.time,LightOneHot.time,LightResidues.residuesTime, LightResidues.residueBudget,LightHistogram.histogramTime,LightHistogram.countTime] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightMaskHashes.time,LightOneHot.time,LightResidues.residuesTime, LightResidues.residueBudget,LightHistogram.histogramTime,LightHistogram.countTime] <;> omega)
    on_goal -1 => (rintro value₂ μ₃ ⟨counts,kept₃⟩ <;> try with_unfolding_none refine Ends.skip ?_))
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
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


