-- Prove2me | Definitions.hex_f2.hex_b6.Def_WSubmissionWeightedGlobalLightTernaryTensorFactoryScaled
-- name    : WSubmissionWeightedGlobalLightTernaryTensorFactoryScaled
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T10:50:50.0133+00:00
-- url     : https://prove2.me/theorems/f2b667ef-4bee-591b-b9c3-570cb70aed02
-- title:
--   W module Submission.Weighted.Global.LightTernaryTensorFactoryScaled
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_3a.hex_f5.Def_WSubmissionWeightedGlobalLightTernaryTensorFactoryReady
import Definitions.hex_9e.hex_34.Def_WSubmissionThreeSumTernaryPairedTensorScaled
import Definitions.hex_6f.hex_6c.Def_WSubmissionThreeSumApspLangCalls
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

noncomputable section
namespace ThreeSum.LightWeightedGlobalTensorFactory
open Light TernaryJointType TernaryPairedTensor
open scoped BigOperators

/-- The checked scalar is exactly the common wanted factorial to the Kth
power times the actual original-endpoint paired potential. The model
premise is an equality of finite weighted record sums, not execution or
solver advice. -/
theorem Ready.run_scaled {N a b d K J config ls rs tensorBase quad powers cols potPowers U : ℕ}
    {S : WeightedSourceCountExecutionFactory.Setup N} {lim : Limits} {μ : ℕ→ℤ}
    {L R : ℕ→ℕ→ℤ} {V : ℤ}
    (H : Ready S lim d K J config ls rs tensorBase quad powers cols potPowers μ L R U V)
    (hleft : ∀ pair∈S.left.records, WeightedGlobalBank.rank (S.front.E.word (S.left.key pair.2))=a)
    (hright : ∀ pair∈S.right.records, WeightedGlobalBank.rank (S.front.E.word (S.right.key pair.2))=b)
    (hQ : ∀ j<S.front.count, WeightedGlobalBank.rank (S.front.Q j)=a+b)
    (P : Fin S.front.count→Type*) [∀ i, Fintype (P i)]
    (A B : ∀ i, P i→Fin (J+2)→ℤ) (s : ℤ)
    (hModel : ∀ (i : Fin S.front.count) (a b c e : Fin (J+2)),
      score S J L R i.val (LightTernaryPairedPolynomial.tensorIndex (J+2) a.val b.val c.val e.val)=
        s*tensor (A i) (B i) a b c e) :
    Meets lim (program S K) 150 d
      [config,ls,S.left.NL,rs,S.right.NL,J,S.left.weightBase,S.right.weightBase,
        tensorBase,S.front.count,S.front.dst,quad,powers,cols,potPowers] μ
      (LightWeightedGlobalTensorDriver.time K J S.left.NL S.right.NL S.front.count S.runtime)
      (fun r ν => r=s^K*((∑ i : Fin S.front.count, ∑ e : Fin K→P i,
          TernaryPairedPotential.rowWeight
            (Sum.elim (fun j => A i (e j)) (fun j => B i (e j)))) : ℤ) ∧
        LightWeightedGlobalTensorDriver.InputKept μ ν quad tensorBase S.front.count ((J+2)^4)) := by
  apply (H.run hleft hright hQ).mono le_rfl
  rintro r ν ⟨hr,hT,hkeep⟩
  refine ⟨hr.trans (TernaryPairedTensorScaled.scaled_total K tensorBase (J+2) ν A B s ?_),hkeep⟩
  intro i a b c e
  rw [hT i.val i.isLt _ (LightTernaryPairedPolynomial.tensorIndex_lt a.isLt b.isLt c.isLt e.isLt)]
  exact hModel i a b c e

end ThreeSum.LightWeightedGlobalTensorFactory
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


