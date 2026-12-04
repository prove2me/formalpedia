-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.OneMeasureSizes.adFun_rdU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T21:15:49.42177+00:00
-- url     : https://prove2.me/submissions/139dd5a3-8fe1-493e-ac59-313982bfc95f

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_5d.hex_81.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_OneMeasureSizes
import Theorems.hex_e0.hex_d6.Thm_GlobalTheory_AllWt_lieFacZ_wtZ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.OneMeasureSizes
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult
  Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt
open scoped ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (T : CoreJ D) (i : Fin D.R.m)
namespace GlobalTheory.IndefiniteRowSideFullHecke.OneMeasureSizes
theorem _root_.solution {s : T.Q.c.F →+* ℂ} (hV : T.V ((i : ℕ) + 1) s = Wc D i) (f : T.R ((i : ℕ) + 1)) :
    adFun T i hV (rdU (T.U ((i : ℕ) + 1) s) f) = phiC T hV (wtA (kapTop D i)) f := by
  unfold adFun phiC CoreJ.phiJ expW
  rw [lieFacZ_wtZ]
end GlobalTheory.IndefiniteRowSideFullHecke.OneMeasureSizes
