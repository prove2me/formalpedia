-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.recX_ties
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T19:47:32.743149+00:00
-- url     : https://prove2.me/submissions/1b35687c-de83-4073-8d2c-131677f6ce45

import Definitions.hex_26.hex_5f.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraMods
import Definitions.hex_41.hex_f1.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TiesGen
import Definitions.hex_f9.hex_6f.Def_Formalism_LocalRingCardinality_SpanPowerMembership_DivXExample
import Definitions.hex_2e.hex_8e.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraRec
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7}
variable (D1 : D7) (W : TwGap D1) (large₂ : LevGapD D1) (h0 : ∀ u, Module.finrank ℂ (D1.mem u).A.Mu0 = 0)
  (rOf : D1.what₂.Word → ℕ → ℕ) (eOf : ℕ → ℕ) (B : D1.what₂.Word → ℕ → Set (G.HH D1))
namespace Formalism.MainNotions.Inhab
theorem _root_.solution (t : Ties (withTw D1 W)) : Ties (recX D1 W large₂ h0 rOf eOf B) :=
  { cdScale_tie := t.cdScale_tie
    dsig_tie := t.dsig_tie
    bu_def := t.bu_def
    tw_cover := t.tw_cover
    baseField_isGalois := t.baseField_isGalois
    ft_occ := t.ft_occ }
end Formalism.MainNotions.Inhab
