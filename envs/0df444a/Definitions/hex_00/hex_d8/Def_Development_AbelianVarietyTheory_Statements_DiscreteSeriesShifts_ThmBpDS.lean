-- Prove2me | Definitions.hex_00.hex_d8.Def_Development_AbelianVarietyTheory_Statements_DiscreteSeriesShifts_ThmBpDS
-- name    : Development_AbelianVarietyTheory_Statements_DiscreteSeriesShifts_ThmBpDS
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T11:09:34.767251+00:00
-- url     : https://prove2.me/theorems/00d8044d-96f7-5450-98f8-b1489566d4f6
-- title:
--   Thm Bp DS
-- statement:
--   Definitions and structural lemmas for Thm Bp DS, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/DiscreteSeriesShifts/ThmBpDS.lean

import Mathlib
import Definitions.hex_b6.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPrAlt
import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace BpJoin
open Formalism.FourierDecayAlt
def ThmBpDS : Prop :=
  ∀ Ch C₀ : ℝ, 0 ≤ C₀ → ∃ C₄ Cg₀ : ℝ, 0 ≤ C₄ ∧ ∀ Cg : ℝ, Cg₀ ≤ Cg →
    ∀ (P : M.Par) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
      [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (p : KB.Pl P Wp Wq)
      (lam lam' : Fin (2 * P.r + P.k + 1) → ℝ) (ka b : ℝ) (n₀ p₀ : ℕ) (R : BranchingSupport.Rep P.k P.r)
      (f : B.Mat P.k P.r → (Wq →L[ℂ] Wp)),
      Formalism.MainNotions.S.ThB.StdHyp Ch Cg P.k P.r (PI.BesselPeriodGGP.eps48 P.k P.r) lam
        (fun i => P.u (i.val + 1)) (fun i => P.u' (i.val + 1))
        (P.T * (1 / ka) ^ (2 * P.r)) (P.T' * (1 / ka) ^ (2 * P.r)) ka b →
      Formalism.MainNotions.S.ThB.AllGaps lam (200 * Formalism.MainNotions.S.ThB.l1 lam' lam) →
      R.IsDS (PI.BesselPeriodGGP.eps48 P.k P.r) lam' →
      (haveI := FiniteDimensional.complete ℂ Wp; PI.CapelliEig.IsKFinCoefT (k := P.k) (r := P.r) R.σ f) →
      ((∀ i ∈ Finset.Icc 1 P.k, P.u i = P.u' i) → n₀ = 30 * (P.r + 1) ^ 2 + 6) →
      (¬ (∀ i ∈ Finset.Icc 1 P.k, P.u i = P.u' i) → n₀ = 0) →
      3 * (P.r + 1) ≤ 2 * p₀ → (p₀ : ℝ) ≤ C₀ * ((P.r : ℝ) + 1) ^ 2 →
      TBB.ThmBpAt p f b C₄ n₀ p₀
end BpJoin


