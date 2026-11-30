-- Prove2me | solution 1 for Formalism.BasicNotions.Idx.thetaL_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:31:28.293598+00:00
-- url     : https://prove2.me/submissions/3cafcf2c-1f3a-49f2-85a7-5d8b580f3ade

import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_19.hex_51.Def_Formalism_LocalRingCardinality_DataNChoice
import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
import Theorems.hex_d5.hex_fc.Thm_Formalism_BasicNotions_descend_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Idx
open NumberField IsDedekindDomain Formalism.BasicNotions
variable (D : D7)
variable {D} (X : DivX D)
namespace Formalism.BasicNotions.Idx
theorem _root_.solution (μ : D.what₂.Tup) (j : ℕ)
    (h : ∀ x : D.what₂.MtL μ j, ∃ y, X.jM j y = D.what₂.thetaP μ j (D.what₂.jMt μ j x)) (x : D.what₂.MtL μ j) :
    X.jM j (thetaL X μ j h x) = D.what₂.thetaP μ j (D.what₂.jMt μ j x) :=
  descend_spec (D.what₂.jMt μ j) (X.jM j) (jM_inj X j) (D.what₂.thetaP μ j) h x
end Formalism.BasicNotions.Idx
