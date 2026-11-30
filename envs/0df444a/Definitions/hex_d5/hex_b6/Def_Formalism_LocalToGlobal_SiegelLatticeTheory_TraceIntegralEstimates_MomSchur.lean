-- Prove2me | Definitions.hex_d5.hex_b6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_MomSchur
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_MomSchur
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T23:57:56.162543+00:00
-- url     : https://prove2.me/theorems/d5b6360b-5ffc-57e6-9eb5-b154de10732f
-- title:
--   Mom Schur
-- statement:
--   Definitions and structural lemmas for Mom Schur, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/MomSchur.lean

import Definitions.hex_d2.hex_0d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_MomFinal
import Definitions.hex_00.hex_1a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FamilyDoubleCosetBesselBoundOfGap
import Definitions.hex_85.hex_37.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ExpansionFromLemmaB
import Definitions.hex_5b.hex_54.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_BesselNVGClosed
import Definitions.hex_9b.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_MomNorm
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
open Matrix MeasureTheory
open scoped InnerProductSpace ENNReal
noncomputable section
namespace Formalism.L2.S.Pv.Mom
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Bridge Formalism.MainNotions.CayleySignature
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def ParamTie (D : D7) (Cn : ℝ) : Prop :=
  ∀ (τ : D.what₂.Tau) (w : D.what₂.Word) (lam' : Fin (2 * D.R.rS + D.R.k + 1) → ℝ),
    l1dist lam' (lamD D τ) ≤ Cn * D.R.k * (D.R.m : ℝ) ^ 3 → IsHCParam lam' →
    0 < kaS D ∧ (∃ h : ℝ, GapAtLeast (epsSH D.R) lam' h ∧ Formalism.FourierDecayAlt.ThreeDimData.GapOK D.R.k D.R.rS h) ∧
      2 ≤ D.R.k ∧ Even D.R.k ∧ eps48 D.R.k D.R.rS = epsSH D.R ∧ IsHCParam (fun i => ((D.hcW w τ).u i : ℝ)) ∧
      ∃ (v : Fin (D.R.k - 1) → ℝ) (b : Fin (2 * D.R.rS + 2) → ℝ), lam' = lam48 D.R.k D.R.rS v b ∧
        InterlacingCondition D.R.k D.R.rS (fun i => ((D.hcW w τ).u i : ℝ)) v b ∧
        HalfIntegralDifference D.R.k D.R.rS (fun i => ((D.hcW w τ).u i : ℝ)) v b ∧ GapBig D.R.k D.R.rS b
def ParamTieF {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (Cg cb Cu cT CT C0 : ℝ) : Prop :=
  ∀ Cn, Formalism.MainNotions.S.OwnEv Fm fun C' Cl x i =>
    Cnt.Hyp0 (Fm.D x i) (Fm.L x i) C' Cl Cg cb Cu cT CT C0 → ParamTie (Fm.D x i) Cn
end Formalism.L2.S.Pv.Mom


