-- Prove2me | solution 1 for GlobalTheory.AscFinInhab.RCh_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T01:56:18.680439+00:00
-- url     : https://prove2.me/submissions/a8b9190b-811d-4488-b4ec-111ce5c96efb

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_4d.hex_84.Def_GroundTheory_GlobalFields_Adele_IntegersLattice
import Definitions.hex_6f.hex_b3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapTop
import Definitions.hex_f9.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousReprSymm
import Theorems.hex_b0.hex_8c.Thm_GlobalTheory_AscFinInhab_infPart_eq_zero_iff
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
open GlobalTheory GlobalTheory.AscFinInhab
open scoped Classical
open Topology
variable {D : D7}
namespace GlobalTheory.AscFinInhab
theorem _root_.solution {m n : ℕ} (u : Mx D m n) : RCh D m n u = 0 ↔ u.map (infPart D) = 0 := by
  constructor
  · intro h
    ext i j
    rw [Matrix.map_apply, Matrix.zero_apply, infPart_eq_zero_iff]
    intro k
    have h1 := congrFun (congrFun (congrFun h i) j) k
    apply (GroundTheory.Global.homeomorphMixedSpace D.host.F).injective
    rw [hms_zero]
    exact h1
  · intro h
    funext i j k
    have h1 : infPart D (u i j) = 0 := by
      exact congrFun (congrFun h i) j
    rw [infPart_eq_zero_iff] at h1
    show GroundTheory.Global.homeomorphMixedSpace D.host.F (fstA D.host.F ((bAE D).repr (u i j) k)) = 0
    rw [h1 k, hms_zero]
end GlobalTheory.AscFinInhab
