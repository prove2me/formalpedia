-- Prove2me | Definitions.hex_78.hex_ea.Def_WSubmissionThreeSumLightExtensionMenuMatrix
-- name    : WSubmissionThreeSumLightExtensionMenuMatrix
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T15:22:09.662582+00:00
-- url     : https://prove2.me/theorems/78ea1364-9f62-5ce4-9880-956270e4bab4
-- title:
--   W module Submission.ThreeSum.LightExtensionMenuMatrix
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_72.hex_d8.Def_WSubmissionThreeSumLightExtensionMultiplyTable
import Definitions.hex_fc.hex_08.Def_WSubmissionThreeSumLightExtensionSeedMatrix
import Definitions.hex_c7.hex_35.Def_WSubmissionThreeSumLightSignedCoefficientMatrix
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
import Definitions.hex_8d.hex_b2.Def_WSubmissionThreeSumApspLangLibSeg
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

noncomputable section
namespace ThreeSum.LightExtensionMenuMatrix
open Light
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
noncomputable local instance (Q : Prop) : Decidable Q := Classical.propDecidable Q

/-- q,context,p,dimension,powers,left,right,table,logical,physical,J. -/
def body (pTable pSeeds pPermute : ℕ) : Stmt :=
  .call pTable [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7] 11 ;;
  .call pSeeds [v 7,v 0,v 2,v 8,v 10 +' k 2] 11 ;;
  .call pPermute [v 8,v 9,v 0 *' v 0,v 10] 11

def extra : Program :=
  [LightExtensionSeedRow.body 2,LightExtensionSeedMatrix.body 15 2 3,
    LightSignedCoefficientLayout.body,LightSignedCoefficientMatrix.body 17,body 14 16 18]

def program : Program := LightExtensionMultiplyTable.program++extra

def time (C : LightExtensionQuotientPredicate.Layout) (q J : ℕ) : ℕ :=
  LightExtensionMultiplyTable.time q (LightExtensionMultiplyCell.time C q)+
  LightExtensionSeedMatrix.time (J+2) q+LightSignedCoefficientMatrix.time (q*q) J+500

variable {lim : Limits}

theorem program_meets {ctx q table logical physical J depth : ℕ}
    (C : LightExtensionQuotientPredicate.Layout) (μ : ℕ → ℤ)
    (f : ℕ → ℕ) (mul : ℕ → ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : depth+9 < lim.depth)
    (hp : 1 < C.p) (hq : 0 < q)
    (H : Seg μ ctx (LightExtensionQuotientPredicate.header C))
    (hctx : ctx+10 ≤ table) (hpow : C.powers+(2*C.dim+1) ≤ table)
    (hmod : C.modulus+(C.dim+1) ≤ table)
    (htable : table+q*q ≤ logical) (hlogical : logical+q*q*(J+2) ≤ physical)
    (hphysical : physical+q*q*(J+2) ≤ C.a)
    (hab : C.a+C.dim ≤ C.b) (hbh : C.b+C.dim ≤ C.h)
    (hh : C.h+C.dim ≤ C.remainder) (hr : C.remainder+2*C.dim ≤ C.productWork)
    (hprod : C.productWork+2*C.dim ≤ C.sumWork)
    (hspace : C.sumWork+2*C.dim ≤ lim.space)
    (hpowRead : ∀ i ≤ 2*C.dim, μ (C.powers+i)=((C.p^i : ℕ) : ℤ))
    (hfRead : ∀ i < C.dim+1, μ (C.modulus+i)=(f i : ℤ))
    (hfBound : ∀ i < C.dim+1, f i < C.p)
    (hword : (LightExtensionMultiplyTable.word q ctx C.p C.dim C.powers C.a C.b : ℤ) ≤ lim.word)
    (hcellWord : (LightExtensionMultiplyCell.word C q ctx : ℤ) ≤ lim.word)
    (hseedWord : (LightExtensionSeedMatrix.word (J+2) q C.p : ℤ) ≤ lim.word)
    (hmul : ∀ x < q, ∀ y < q, mul x y < q)
    (hspec : ∀ a < q, ∀ b < q,
      let z := LightPairSearch.first (LightPairSearch.goodCode q
        (LightExtensionQuotientSearch.good C (LightExtensionQuotientPredicate.digits C.p a)
          (LightExtensionQuotientPredicate.digits C.p b) f)) (q*q)
      0 < z ∧ z ≤ q*q ∧ (z-1)%q=mul a b) :
    Meets lim program 19 depth
      [q,ctx,C.p,C.dim,C.powers,C.a,C.b,table,logical,physical,J] μ (time C q J)
      (fun _ ν => (∀ r < q*q, ∀ i < J+2,
        ν (physical+r*(J+2)+i)=
          (LightExtensionSeedMatrix.value mul q C.p r (TernarySignedLayout.offset J i) : ℤ)) ∧
        Kept μ ν table) := by
  have hqWord : ((q*q : ℕ) : ℤ) ≤ lim.word := by
    unfold LightExtensionSeedMatrix.word at hseedWord; omega
  have hJWord : ((J+2 : ℕ) : ℤ) ≤ lim.word := by
    unfold LightExtensionSeedMatrix.word at hseedWord; omega
  have hpWord : (C.p : ℤ) ≤ lim.word := by
    unfold LightExtensionSeedMatrix.word at hseedWord; omega
  have hc := (LightExtensionMultiplyTable.program_meets C μ f mul hw (by omega) hp hq
    H hctx hpow hmod (by omega) hab hbh hh hr hprod hspace hpowRead hfRead hfBound
    hword hcellWord hmul hspec).append extra
  apply Meets.of_body (show program[19]?=some (body 14 16 18) from rfl)
  unfold body time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hc) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    on_goal -1 => (rintro X μ₁ ⟨tableValues,keep₁⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (LightExtensionSeedMatrix.meets (depth := depth+1) (table := table) (q := q) (p := C.p) (dst := logical) (len := J+2) (show program[16]?=some (LightExtensionSeedMatrix.body 15 2 3) from rfl) (show program[15]?=some (LightExtensionSeedRow.body 2) from rfl) (show program[2]?=some (LightRadixDigit.body 3) from rfl) (show program[3]?=some LightSmallDivide.body from rfl) μ₁ mul hw (by omega) hq (by omega) htable (by omega) tableValues hmul hseedWord _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (LightExtensionSeedMatrix.meets (depth := depth+1) (table := table) (q := q) (p := C.p) (dst := logical) (len := J+2) (show program[16]?=some (LightExtensionSeedMatrix.body 15 2 3) from rfl) (show program[15]?=some (LightExtensionSeedRow.body 2) from rfl) (show program[2]?=some (LightRadixDigit.body 3) from rfl) (show program[3]?=some LightSmallDivide.body from rfl) μ₁ mul hw (by omega) hq (by omega) htable (by omega) tableValues hmul hseedWord) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    on_goal -1 => (rintro Y μ₂ ⟨seedValues,keep₂⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  let coeff := fun r i => (LightExtensionSeedMatrix.value mul q C.p r i : ℤ)
  have coeffBound (r : ℕ) (hr : r < q*q) (i : ℕ) (hi : i < J+2) : |coeff r i| ≤ (C.p : ℤ) := by
    change |((LightExtensionSeedMatrix.value mul q C.p r i : ℕ) : ℤ)| ≤ (C.p : ℤ)
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    unfold LightExtensionSeedMatrix.value
    exact_mod_cast (Nat.mod_lt (LightExtensionSeedRow.trajectory mul (r/q) (r%q) i) (by omega)).le
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (LightSignedCoefficientMatrix.meets (depth := depth+1) (src := logical) (dst := physical) (rows := q*q) (J := J) (U := C.p) (show program[18]?=some (LightSignedCoefficientMatrix.body 17) from rfl) (show program[17]?=some LightSignedCoefficientLayout.body from rfl) μ₂ coeff hw (by omega) hlogical (by omega) seedValues coeffBound hpWord hqWord hJWord _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (LightSignedCoefficientMatrix.meets (depth := depth+1) (src := logical) (dst := physical) (rows := q*q) (J := J) (U := C.p) (show program[18]?=some (LightSignedCoefficientMatrix.body 17) from rfl) (show program[17]?=some LightSignedCoefficientLayout.body from rfl) μ₂ coeff hw (by omega) hlogical (by omega) seedValues coeffBound hpWord hqWord hJWord) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    on_goal -1 => (rintro Z ν ⟨values,keep₃⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  refine ⟨values,?_⟩
  intro a ha
  exact (keep₃ a (Or.inl (by omega))).trans ((keep₂ a (Or.inl (by omega))).trans (keep₁ a ha))

end ThreeSum.LightExtensionMenuMatrix
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


