-- Prove2me | Definitions.hex_f8.hex_2e.Def_CompanionTheory_AutomorphicTheory_CompactTopologicalForms_FinalS
-- name    : CompanionTheory_AutomorphicTheory_CompactTopologicalForms_FinalS
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T23:46:04.660523+00:00
-- url     : https://prove2.me/theorems/f82e1547-d6e4-51af-8e93-1e1894584475
-- title:
--   Final S
-- statement:
--   Definitions and structural lemmas for Final S, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/CompactTopologicalForms/FinalS.lean

import Definitions.hex_da.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CptCopy2
import Definitions.hex_69.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSETopFinal
import Definitions.hex_fe.hex_d5.Def_CompanionTheory_AutomorphicTheory_CompactTopologicalForms_JacobiFieldSquareIntegrable
import Definitions.hex_83.hex_b5.Def_CompanionTheory_AutomorphicTheory_DiscreteGroupWaves_NFTopFormCpt
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.P.CutBP.CompactFormNormalFormDomination
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
noncomputable section
def NFTopDomAllJ : Prop :=
  ∀ Cb : ℝ, ∃ Cc : ℝ, ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par) (p : KB.Pl P Wp Wq)
    (f : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (A₀ : ℝ) (p₀ : ℕ) (χ : ℝ → ℝ) (Y : Finset ℝ) (N : ℕ),
    NFHyp Cb Cc p f A₀ p₀ χ N → B.JF p.T.base f ∈ FFKB p → ∀ w, TBB.AdmW P p.l0 Y w → w.length ≤ N →
      NFTopDom p χ (TBBx4.fpm p f (fun _ => ContinuousLinearMap.id ℂ Wq) p₀) w
end
end Formalism.FourierDecayAlt.P.CutBP.CompactFormNormalFormDomination
namespace Formalism.FourierDecayAlt.P.CutBPEq.CompactFormNormalFormDomination
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.TBB Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP2 Formalism.FourierDecayAlt.P.CutBP.CompactFormNormalFormDomination MeasureTheory
open scoped ENNReal
noncomputable section
end
end Formalism.FourierDecayAlt.P.CutBPEq.CompactFormNormalFormDomination


