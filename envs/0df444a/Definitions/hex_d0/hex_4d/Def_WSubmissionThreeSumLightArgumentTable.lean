-- Prove2me | Definitions.hex_d0.hex_4d.Def_WSubmissionThreeSumLightArgumentTable
-- name    : WSubmissionThreeSumLightArgumentTable
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T15:19:15.133148+00:00
-- url     : https://prove2.me/theorems/d04df645-f39a-5b11-b4ec-8a415994a499
-- title:
--   W module Submission.ThreeSum.LightArgumentTable
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_dc.hex_e2.Def_WSubmissionThreeSumLightFiniteTable
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
import Definitions.hex_8d.hex_b2.Def_WSubmissionThreeSumApspLangLibSeg
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! Fixed-length runtime metadata headers are written by actual store instructions. -/
namespace ThreeSum.LightArgumentTable
open Light

def stores (offset : ℕ) : ℕ → Stmt
  | 0 => .skip
  | n+1 => .store (v 0 +' k offset) (v (offset+1)) ;; stores (offset+1) n

variable {lim : Limits} {P : Program} {depth : ℕ}

theorem stores_ends (xs : List ℤ) (base offset : ℕ) (loc μ : ℕ → ℤ)
    (hbase : loc 0=(base : ℤ))
    (hread : ∀ (i : ℕ) (hi : i<xs.length), loc (offset+i+1)=xs.getD i 0)
    (hw : (lim.space : ℤ)≤lim.word) (hspace : base+offset+xs.length≤lim.space) :
    Ends lim P depth (stores offset xs.length) ⟨loc,μ⟩ (5*xs.length)
      (fun σ => σ.loc=loc ∧ Seg σ.mem (base+offset) xs ∧
        SameOutside μ σ.mem (base+offset) xs.length) := by
  induction xs generalizing offset μ with
  | nil => exact Ends.skip ⟨rfl,Seg.nil,SameOutside.refl⟩
  | cons x xs ih =>
    have haddr : base+offset<lim.space := by simp only [List.length_cons] at hspace; omega
    have haddrWord : ((base+offset : ℕ) : ℤ)≤lim.word :=
      (Int.ofNat_le.mpr (Nat.le_of_lt haddr)).trans hw
    have hoff : (offset : ℤ)≤lim.word := by omega
    have hx : loc (offset+1)=x := by simpa only [Nat.add_zero,List.getD_cons_zero] using hread 0 (by simp)
    simp only [List.length_cons,stores]
    refine Ends.seq 5 (5*xs.length) ?_ (by omega)
    refine Ends.storeLast ?_ (hs := by (focus
                                         try have := Std.space_le (by assumption)
                                         try have := Std.const_le (by assumption)
                                         simp [Limits.Addr, abs_le, -abs_mul, hbase,hx,haddr,haddrWord,hoff] <;> omega)) (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
    have hrest := ih (offset+1) (Function.update μ (base+offset) x)
      (fun i hi => by simpa only [List.getD_cons_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hread (i+1) (by simpa only [List.length_cons] using Nat.succ_lt_succ hi))
      (by simp only [List.length_cons] at hspace; omega)
    simp only [Expr.val,Op.eval,hbase,hx,←Nat.cast_add,Int.toNat_natCast]
    apply hrest.mono le_rfl
    rintro σ ⟨hloc,hseg,hkeep⟩
    refine ⟨hloc,?_,?_⟩
    · rw [seg_cons]
      refine ⟨?_,?_⟩
      · have hh := hkeep (base+offset) (Or.inl (by omega))
        simpa using hh
      · simpa only [Nat.add_assoc] using hseg
    · intro a ha
      rw [hkeep a (by omega)]
      exact Function.update_of_ne (by omega) _ _

theorem meets {proc N : ℕ} (hp : P[proc]?=some (stores 0 N))
    (xs : List ℤ) (hlen : xs.length=N) (base : ℕ) (μ : ℕ → ℤ)
    (hw : (lim.space : ℤ)≤lim.word) (hspace : base+N≤lim.space) :
    Meets lim P proc depth ((base : ℤ)::xs) μ (5*N)
      (fun z ν => z=(base : ℤ) ∧ Seg ν base xs ∧ SameOutside μ ν base N) := by
  apply Meets.of_body hp
  have hh := stores_ends (P := P) (depth := depth) xs base 0 (frame ((base : ℤ)::xs)) μ rfl
    (fun i hi => by simp [frame]) hw (by simpa [hlen] using hspace)
  rw [hlen] at hh
  apply hh.mono le_rfl
  rintro σ ⟨hloc,hseg,hkeep⟩
  refine ⟨?_,by simpa using hseg,by simpa using hkeep⟩
  rw [hloc]
  rfl

end ThreeSum.LightArgumentTable
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


