-- Prove2me | Definitions.hex_0c.hex_4e.Def_WSubmissionThreeSumLightTernaryInversePass
-- name    : WSubmissionThreeSumLightTernaryInversePass
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T08:13:17.102154+00:00
-- url     : https://prove2.me/theorems/0c4ed03d-3957-5adf-b009-e42620586ae2
-- title:
--   W module Submission.ThreeSum.LightTernaryInversePass
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_3d.hex_f8.Def_WSubmissionThreeSumLightTernaryLookup
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_53.hex_1b.Def_WSubmissionThreeSumLightSubsetAddress
import Definitions.hex_b9.hex_89.Def_WSubmissionThreeSumTernaryQuery
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Actual pass over a compressed ternary bank

The metadata contains a digit and three lower word codes per stored address.
The machine searches the compact sorted-code segment, reads source values,
performs the three-state zeta arithmetic, and writes exactly one output cell
per stored address. This module charges lookup and value work. Construction
of the enumerated codes and metadata is a separate prerequisite.
-/

namespace ThreeSum.LightTernaryInversePass

set_option maxHeartbeats 2000000

open Light ThreeSum.TernaryQuery ThreeSum.LightSubsetAddress

variable {lim : Limits} {P : Program}

theorem abs_sub_le_sum (a b : ℤ) : |a-b| ≤ |a|+|b| := by
  simpa only [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)

def roundBody (pCell : ℕ) : Stmt :=
  .call pCell [v 0,v 1,v 2,v 3,M (v 4 +' v 7),
    M (v 4 +' v 1 +' v 7),M (v 4 +' k 2 *' v 1 +' v 7),
    M (v 4 +' k 3 *' v 1 +' v 7),v 5] 8 ;;
  .store (v 6 +' v 7) (v 8)

/-- Arguments: code base, count, powers base, lookup width, four-row metadata,
source values, destination values. Only the compressed count is traversed. -/
def body (pCell : ℕ) : Stmt := .for 7 (v 1) (roundBody pCell)

def time (L n : ℕ) : ℕ := n * (LightTernaryLookup.time L + 100) + 20

def values (digits : ℕ → Fin 3) (ix : Fin 3 → ℕ → ℕ) (f : ℕ → ℤ) (j : ℕ) : ℤ :=
  inverseDigit (fun e => f (ix e j)) (digits j)

/-- A semantic bridge from the compact metadata to the exact coordinate stage.
Only lower digit metadata must agree; higher slots can duplicate an address.
-/
theorem values_eq_coordinateInverse {N : ℕ} (enumeration : ℕ →
    ThreeSum.TernaryJointType.TritWord N) (i : Fin N)
    (digits : ℕ → Fin 3) (ix : Fin 3 → ℕ → ℕ)
    (F : ThreeSum.TernaryJointType.TritWord N → ℤ) (j : ℕ)
    (hdigit : digits j = enumeration j i)
    (hindex : ∀ e ≤ digits j, enumeration (ix e j) =
      Function.update (enumeration j) i e) :
    values digits ix (fun k => F (enumeration k)) j =
      coordinateInverse i F (enumeration j) := by
  unfold values coordinateInverse
  rw [← hdigit]
  apply inverseDigit_congr_below
  intro e he
  dsimp only
  rw [hindex e he]

def Inv (μ : ℕ → ℤ) (a n powers L keyBase src dst : ℕ)
    (digits : ℕ → Fin 3) (ix : Fin 3 → ℕ → ℕ) (f : ℕ → ℤ)
    (j : ℕ) (σ : State) : Prop :=
  ∃ r : ℤ, σ = ⟨frame [a,n,powers,L,keyBase,src,dst,j,r],
    wrote μ dst (values digits ix f) j⟩

theorem meets {pMain pCell pSearch pValue a n powers W L keyBase src dst d U : ℕ}
    (hmain : P[pMain]? = some (body pCell))
    (hcell : P[pCell]? = some (LightTernaryLookup.body pSearch pValue))
    (hsearch : P[pSearch]? = some (LightBandLookup.searchBody pSearch))
    (hvalue : P[pValue]? = some LightTernaryCell.inverseBody)
    (μ : ℕ → ℤ) (codes f : ℕ → ℤ) (digits : ℕ → Fin 3)
    (ix : Fin 3 → ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (ha : a+n ≤ dst) (hsrc : src+n ≤ dst)
    (hmeta : keyBase+4*n ≤ dst) (hpows : powers+(W+1) ≤ dst)
    (hdst : dst+n ≤ lim.space)
    (hword : ((n+2^(W+1)+16 : ℕ) : ℤ) ≤ lim.word)
    (hcodes : ∀ i < n, μ (a+i) = codes i)
    (hsource : ∀ i < n, μ (src+i) = f i)
    (hpowers : Powers μ powers W)
    (hsorted : ∀ i k, i < k → k < n → codes i < codes k)
    (hindex : ∀ e j, j < n → ix e j < n)
    (hmd : ∀ j < n, μ (keyBase+j) = ((digits j).val : ℤ))
    (hm0 : ∀ j < n, μ (keyBase+n+j) = codes (ix 0 j))
    (hm1 : ∀ j < n, μ (keyBase+2*n+j) = codes (ix 1 j))
    (hm2 : ∀ j < n, μ (keyBase+3*n+j) = codes (ix 2 j))
    (hf : ∀ j < n, |f j| ≤ U) (hvalword : 4*(U : ℤ)+3 ≤ lim.word)
    (hL : L ≤ W) (hn : n < 2^L) (hd : d+L+2 ≤ lim.depth) :
    Meets lim P pMain d [a,n,powers,L,keyBase,src,dst] μ (time L n)
      (fun _ μ' => (∀ j < n, μ' (dst+j) = values digits ix f j) ∧
        SameOutside μ μ' dst n) := by
  apply Meets.of_body hmain
  unfold body time
  refine Ends.for (Inv μ a n powers L keyBase src dst digits ix f) n
    (LightTernaryLookup.time L + 85) ?start ?round ?done ?bound
    (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
  case start =>
    refine ⟨0, ?_⟩
    simp [Inv, update_frame_setLocal, wrote_zero]
    change frame [(a : ℤ),n,powers,L,keyBase,src,dst,0] =
      frame ([(a : ℤ),n,powers,L,keyBase,src,dst,0] ++ [0])
    exact (frame_append_zeros _ 1).symm
  case round =>
    rintro j _ hj _ ⟨r,rfl⟩
    let μj := wrote μ dst (values digits ix f) j
    have hkeep : ∀ x < dst, μj x = μ x := by
      intro x hx
      exact wrote_rest (Or.inl hx)
    have hc0 : ∀ i < n, μj (a+i) = codes i := by
      intro i hi
      rw [hkeep _ (by omega),hcodes i hi]
    have hs0 : ∀ i < n, μj (src+i) = f i := by
      intro i hi
      rw [hkeep _ (by omega),hsource i hi]
    have hp0 : Powers μj powers W := by
      intro i hi
      rw [hkeep _ (by omega),hpowers i hi]
    have hdig : μj (keyBase+j) = ((digits j).val : ℤ) := by
      rw [hkeep _ (by omega),hmd j hj]
    have hm0j : μj (keyBase+n+j) = codes (ix 0 j) := by
      rw [hkeep _ (by omega),hm0 j hj]
    have hm1j : μj (keyBase+2*n+j) = codes (ix 1 j) := by
      rw [hkeep _ (by omega),hm1 j hj]
    have hm2j : μj (keyBase+3*n+j) = codes (ix 2 j) := by
      rw [hkeep _ (by omega),hm2 j hj]
    have ha0 : ((keyBase : ℤ)+(n : ℤ)+(j : ℤ)).toNat = keyBase+n+j := by
      rw [← Nat.cast_add, ← Nat.cast_add, Int.toNat_natCast]
    have ha1 : ((keyBase : ℤ)+2*(n : ℤ)+(j : ℤ)).toNat = keyBase+2*n+j := by
      rw [show (2 : ℤ)*(n : ℤ) = ((2*n : ℕ) : ℤ) by push_cast; rfl,
        ← Nat.cast_add, ← Nat.cast_add, Int.toNat_natCast]
    have ha2 : ((keyBase : ℤ)+3*(n : ℤ)+(j : ℤ)).toNat = keyBase+3*n+j := by
      rw [show (3 : ℤ)*(n : ℤ) = ((3*n : ℕ) : ℤ) by push_cast; rfl,
        ← Nat.cast_add, ← Nat.cast_add, Int.toNat_natCast]
    have hc := LightTernaryLookup.inverse_meets (d := d+1) hcell hsearch hvalue
      μj codes (digits j) (fun e => f (ix e j)) hw
      (by omega) (by omega) (by omega) hword hc0 hp0 hsorted
      (hindex 0 j hj) (hindex 1 j hj) (hindex 2 j hj)
      (hs0 _ (hindex 0 j hj)) (hs0 _ (hindex 1 j hj)) (hs0 _ (hindex 2 j hj))
      (fun e => hf _ (hindex e j hj)) hvalword hL hn (by omega)
    have hv : |values digits ix f j| ≤ 4*(U : ℤ) := by
      unfold values inverseDigit
      dsimp only
      split_ifs <;> have h0 := hf _ (hindex 0 j hj) <;>
        have h1 := hf _ (hindex 1 j hj) <;> have h2 := hf _ (hindex 2 j hj)
      · omega
      · exact (abs_sub_le_sum _ _).trans (by omega)
      · have hm : |2 * f (ix 1 j)| ≤ 2 * (U : ℤ) := by
          rw [abs_mul]
          norm_num
          omega
        calc
          |f (ix 2 j) - 2 * f (ix 1 j) + f (ix 0 j)| ≤
              |f (ix 2 j) - 2 * f (ix 1 j)| + |f (ix 0 j)| := abs_add_le _ _
          _ ≤ (|f (ix 2 j)| + |2 * f (ix 1 j)|) + |f (ix 0 j)| :=
            add_le_add (abs_sub_le_sum _ _) le_rfl
          _ ≤ 4*(U : ℤ) := by omega

    unfold roundBody
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      first | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hc) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, μj,hdig,ha0,ha1,ha2,hm0j,hm1j,hm2j,LightTernaryLookup.time, LightBandLookup.searchTime,LightTernaryCell.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [μj,hdig,ha0,ha1,ha2,hm0j,hm1j,hm2j,LightTernaryLookup.time, LightBandLookup.searchTime,LightTernaryCell.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, μj,hdig,ha0,ha1,ha2,hm0j,hm1j,hm2j,LightTernaryLookup.time, LightBandLookup.searchTime,LightTernaryCell.time] <;> omega)
      on_goal -1 => (rintro out μ' ⟨hout,hmem⟩ <;> try with_unfolding_none refine Ends.skip ?_))
    subst μ'
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.storeToThen (dst+j) (values digits ix f j) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hout,values, LightTernaryLookup.time,LightBandLookup.searchTime,LightTernaryCell.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [hout,values, LightTernaryLookup.time,LightBandLookup.searchTime,LightTernaryCell.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, hout,values, LightTernaryLookup.time,LightBandLookup.searchTime,LightTernaryCell.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨by simp,out,?_⟩
    simp [Inv, update_frame_setLocal, wrote_succ, μj]
  case done =>
    rintro _ _ ⟨r,rfl⟩
    refine ⟨fun j hj => wrote_done hj, ?_⟩
    intro x hx
    exact wrote_rest hx
  case bound =>
    rintro j _ hj _ ⟨r,rfl⟩
    (focus
      try have := Std.space_le (by assumption)
      try have := Std.const_le (by assumption)
      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)

def program : Program := [body 1, LightTernaryLookup.body 2 3,
  LightBandLookup.searchBody 2, LightTernaryCell.inverseBody]

theorem time_bound (L n : ℕ) : time L n ≤ 800*(L+1)*(n+1) := by
  have h := LightTernaryLookup.time_bound L
  unfold time
  nlinarith

end ThreeSum.LightTernaryInversePass
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


