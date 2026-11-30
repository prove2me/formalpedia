-- Prove2me | solution 1 for termAttrConst_gFun
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:57:49.403441+00:00
-- url     : https://prove2.me/submissions/1925fe15-c284-4da6-9640-6be1d09ce340

import Mathlib
import Definitions.hex_bc.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_GenericityConstantDoubleCosets
import Definitions.hex_9a.hex_a9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TermAttrConst
import Theorems.hex_bf.hex_1a.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_termGFun_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem _root_.solution (D : Formalism.BasicNotions.D7) (u u' : D.what₂.Word)
    (F0 : Formalism.MainNotions.S.FlagG (Formalism.MainNotions.S.VS D) D.R.rS ((Formalism.MainNotions.S.Lat.Tu D u : ℕ) : D.host.E))
    (Λ : Submodule (NumberField.RingOfIntegers D.host.E) (Formalism.MainNotions.S.VS D).V) (hΛ : Formalism.MainNotions.S.IsRowLat D F0 Λ) :
    Formalism.L2.SG.TermDef.GFun Λ (Formalism.MainNotions.S.lf D F0) (Formalism.L2.SG.TermDef.PD D Λ (Formalism.MainNotions.S.lf D F0) u') :=
  PI.TermAttrConst.UnitaryGroupMassFormula.termGFun_holds D u u' F0 Λ hΛ
