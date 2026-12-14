-- Prove2me | Definitions.hex_3a.hex_da.Def_WSubmissionThreeSumLightBandCandidatesTable
-- name    : WSubmissionThreeSumLightBandCandidatesTable
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T16:44:01.986255+00:00
-- url     : https://prove2.me/theorems/3ada6b2d-f2e3-516c-a9d0-f5fd4629e6c3
-- title:
--   W module Submission.ThreeSum.LightBandCandidatesTable
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_5f.hex_46.Def_WSubmissionThreeSumLightBandCandidatesRow
import Definitions.hex_d2.hex_ba.Def_WSubmissionThreeSumBandCandidateRowsMemory
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! # Actual rectangular owner records with two nested loops -/

namespace ThreeSum.LightBandCandidatesTable

open Light BandCandidateRows

set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

def body (pRow : ℕ) : Stmt :=
  .for 4 (v 2) (
    .call pRow [v 0 +' v 4 *' v 3,v 1 +' k 4 *' (v 4 *' v 3),v 3,v 4] 5)

def time (m n : ℕ) : ℕ := m*(LightBandCandidatesRow.time n+100)+6

def Inv (μ : ℕ → ℤ) (mode : Mode) (f : ℕ → ℕ → ℕ)
    (src dst m n i : ℕ) (σ : State) : Prop :=
  ∃ (r : ℤ) (ν : ℕ → ℤ),
    σ=⟨frame [src,dst,m,n,i,r],ν⟩ ∧
    (∀ x < i, ∀ y < n, Seg ν (dst+4*(x*n+y)) (make mode x y (f x y)).cells) ∧
    SameOutside μ ν dst (4*(m*n))

variable {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ}
    {src dst m n U : ℕ} {f : ℕ → ℕ → ℕ}

theorem meets {pMain pRow pCell : ℕ} (mode : Mode)
    (hmain : P[pMain]?=some (body pRow))
    (hrow : P[pRow]?=some (LightBandCandidatesRow.body pCell))
    (hcell : P[pCell]?=some (LightBandCandidatesCell.body mode))
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+1 < lim.depth)
    (hsrc : src+m*n ≤ dst) (hspace : dst+4*(m*n) ≤ lim.space)
    (hword : ((U+10 : ℕ) : ℤ) ≤ lim.word) (hm : m ≤ U) (hn : n ≤ U)
    (hf : ∀ i < m, ∀ j < n, f i j ≤ U)
    (hread : ∀ i < m, ∀ j < n, μ (src+i*n+j)=(f i j : ℤ)) :
    Meets lim P pMain d [src,dst,m,n] μ (time m n)
      (fun _ ν =>
        (∀ i < m, ∀ j < n, Seg ν (dst+4*(i*n+j)) (make mode i j (f i j)).cells) ∧
        SameOutside μ ν dst (4*(m*n))) := by
  have hmWord : (m : ℤ) ≤ lim.word := (Int.ofNat_le.mpr (by omega : m ≤ U+10)).trans hword
  have hnWord : (n : ℤ) ≤ lim.word := (Int.ofNat_le.mpr (by omega : n ≤ U+10)).trans hword
  apply Meets.of_body hmain
  unfold body time
  refine Ends.for (Inv μ mode f src dst m n) m
    (LightBandCandidatesRow.time n+92) ?start ?round ?done ?bound
  case start =>
    refine ⟨0,μ,?_,?_,SameOutside.refl⟩
    · simp [update_frame_setLocal]
      exact (frame_append_zeros [src,dst,m,n,0] 1).symm
    · intro x hx; omega
  case round =>
    rintro i _ hi _ ⟨r,ν,rfl,written,kept⟩
    have hprod := Nat.mul_le_mul_right n (show i+1 ≤ m by omega)
    simp only [Nat.add_mul,Nat.one_mul] at hprod
    have hmulWord : (i : ℤ)*(n : ℤ) ≤ lim.word :=
      (by exact_mod_cast (show i*n ≤ lim.space by omega) :
        (i : ℤ)*(n : ℤ) ≤ (lim.space : ℤ)).trans hw
    have hmulNonneg : (0 : ℤ) ≤ (i : ℤ)*(n : ℤ) := by positivity
    have hfourWord : 4*((i : ℤ)*(n : ℤ)) ≤ lim.word :=
      (by exact_mod_cast (show 4*(i*n) ≤ lim.space by omega) :
        4*((i : ℤ)*(n : ℤ)) ≤ (lim.space : ℤ)).trans hw
    have hfourNonneg : (0 : ℤ) ≤ 4*((i : ℤ)*(n : ℤ)) := by positivity
    have hread' : ∀ j < n, ν (src+i*n+j)=(f i j : ℤ) := by
      intro j hj
      rw [kept _ (Or.inl (by omega))]
      exact hread i hi j hj
    have hc := LightBandCandidatesRow.meets (d := d+1) (μ := ν)
      (src := src+i*n) (dst := dst+4*(i*n)) (n := n) (outer := i) (f := f i)
      mode hrow hcell hw (by omega) (by omega) (by omega) hword hn (by omega)
      (hf i hi) hread'
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      first | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hc) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightBandCandidatesRow.time,LightBandCandidatesCell.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightBandCandidatesRow.time,LightBandCandidatesCell.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, LightBandCandidatesRow.time,LightBandCandidatesCell.time] <;> omega)
      on_goal -1 => (rintro value ν₁ ⟨hrows,hkeep⟩ <;> try with_unfolding_none refine Ends.skip ?_))
    refine ⟨by simp,value,ν₁,by simp [update_frame_setLocal],?_,?_⟩
    · intro x hx y hy
      rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hx | rfl
      · have hxy := index_lt hx hy
        exact (written x hx y hy).of_sameOutside hkeep
          (Or.inl (by simp [Record.cells]; omega))
      · simpa only [show dst+4*(x*n)+4*y=dst+4*(x*n+y) by ring] using hrows y hy
    · intro a ha
      rw [hkeep a (by unfold Outside at *; omega),kept a ha]
  case done =>
    rintro _ _ ⟨r,ν,rfl,written,kept⟩
    exact ⟨written,kept⟩
  case bound =>
    rintro i _ _ _ ⟨r,ν,rfl,_,_⟩
    (focus
      try have := Std.space_le (by assumption)
      try have := Std.const_le (by assumption)
      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)

theorem meets_segment {pMain pRow pCell : ℕ} (mode : Mode)
    (hmain : P[pMain]?=some (body pRow))
    (hrow : P[pRow]?=some (LightBandCandidatesRow.body pCell))
    (hcell : P[pCell]?=some (LightBandCandidatesCell.body mode))
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+1 < lim.depth)
    (hsrc : src+m*n ≤ dst) (hspace : dst+4*(m*n) ≤ lim.space)
    (hword : ((U+10 : ℕ) : ℤ) ≤ lim.word) (hm : m ≤ U) (hn : n ≤ U)
    (hf : ∀ i < m, ∀ j < n, f i j ≤ U)
    (hread : ∀ i < m, ∀ j < n, μ (src+i*n+j)=(f i j : ℤ)) :
    Meets lim P pMain d [src,dst,m,n] μ (time m n)
      (fun _ ν => Seg ν dst (cells (rect m n (fun i j => make mode i j (f i j)))) ∧
        SameOutside μ ν dst (4*(m*n))) :=
  (meets mode hmain hrow hcell hw hd hsrc hspace hword hm hn hf hread).mono le_rfl
    (fun _ _ h => ⟨seg_rect _ h.1,h.2⟩)

def program (mode : Mode) : Program :=
  [body 1,LightBandCandidatesRow.body 2,LightBandCandidatesCell.body mode]

end ThreeSum.LightBandCandidatesTable
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


