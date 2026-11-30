-- Prove2me | solution 1 for Formalism.L2.SG.Pf.CarrierSz.thr_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:59:40.659048+00:00
-- url     : https://prove2.me/submissions/94363af6-f3af-4353-bd55-3c5b2cdcb43a

import Mathlib
import Definitions.hex_c0.hex_29.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingNumericalData
import Definitions.hex_8b.hex_5d.Def_Formalism_HermitianCurvature_StatementJCT
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_de.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SupremumAIsMajorant
import Definitions.hex_e5.hex_be.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierSizes
import Theorems.hex_4b.hex_4a.Thm_Formalism_FourierDecayAlt_P_threshold_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.CarrierSz
open Formalism.FourierDecayAlt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)]
  [∀ x, NormedAddCommGroup (Wq x)] [∀ x, InnerProductSpace ℂ (Wq x)]
namespace Formalism.L2.SG.Pf.CarrierSz
theorem _root_.solution (S : C.HidaSetting E Wp Wq) (hCA : 0 ≤ S.CA) (hg : 0 < S.G.g) (hv : 0 < S.G.v) (hI : 0 < S.G.lenI) :
    (∀ b v, 0 ≤ S.base.szD b v) ∧ (∀ b s v, 0 ≤ S.base.szL b s v) := by
  have hM := Formalism.FourierDecayAlt.P.threshold_mono
  refine ⟨fun b v => ?_, fun b s v => ?_⟩
  · change 0 ≤ J.thrS S.G S.CA S.de S.de' S.T S.T' S.l b 1 (S.pl v)
    exact (hM _ S.G S.CA S.CA S.de S.de' S.T S.T' S.l hCA le_rfl hg hv hI b 1 (S.pl v)).1
  · change 0 ≤ (if b + s ≤ S.G.r + 1 then J.thrS S.G S.CA S.de S.de' S.T S.T' S.l b (s + 1) (S.pl v)
      else 2 * J.thrP S.G S.CA S.de S.de' S.T S.T' S.l b (S.pl v))
    have h := hM _ S.G S.CA S.CA S.de S.de' S.T S.T' S.l hCA le_rfl hg hv hI b (s + 1) (S.pl v)
    split_ifs
    · exact h.1
    · linarith [h.2.2.1]
end Formalism.L2.SG.Pf.CarrierSz
