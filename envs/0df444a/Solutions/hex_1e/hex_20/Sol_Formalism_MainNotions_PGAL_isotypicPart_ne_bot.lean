-- Prove2me | solution 1 for Formalism.MainNotions.PGAL.isotypicPart_ne_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:37:42.791292+00:00
-- url     : https://prove2.me/submissions/61105a80-f13d-449a-a503-28af7557419b

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_d3.hex_68.Def_Formalism_LocalRingCardinality_DataAmbForm
import Definitions.hex_bc.hex_87.Def_Formalism_LocalRingCardinality_DataRRMetric
import Definitions.hex_15.hex_cd.Def_Formalism_SharpRestriction_Divisibility_InnerProductFormulaField
import Definitions.hex_14.hex_c9.Def_Formalism_SharpRestriction_Divisibility_GoodPartEigenspaceKernelSplitting

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.PGAL
open Formalism.BasicNotions NumberField
attribute [instance] CjDat.iMt CjDat.iMti CjDat.iMtf CjDat.iMj CjDat.iMji CjDat.iMjf
variable (D : D7) (L : SizeData₂ D) (Z : DivX D) (Y : Loc D Z) (Cj : CjFam D)
namespace Formalism.MainNotions.PGAL
theorem _root_.solution {D : D7} {Z : DivX D} (E : EigIdx D Z) (j : ℕ) (π : D.what₂.FT) (h : D.what₂.isot j π ≠ ⊥) :
    DV.sum₃ E j (E.cOf π) ≠ ⊥ := by
  intro h0
  apply h
  have : D.what₂.isot j π ≤ DV.sum₃ E j (E.cOf π) :=
    le_iSup₂ (f := fun (π' : D.what₂.FT) (_ : E.cOf π' = E.cOf π) => D.what₂.isot j π') π rfl
  exact le_bot_iff.mp (h0 ▸ this)
end Formalism.MainNotions.PGAL
