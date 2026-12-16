-- Prove2me | solution 1 for GlobalTheory.Mum.Recog.qPt_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T07:54:47.127785+00:00
-- url     : https://prove2.me/submissions/75fc0c22-195e-48e4-a5b2-b1c85ecc579e

import Mathlib
import Definitions.hex_a0.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilIsIffPull
import Definitions.hex_ff.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionLabelSystemsSeriesScalarIndependentOfLeve
import Definitions.hex_8c.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionPairingValuesOfFamiliesValues
import Definitions.hex_96.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusTorsionPointsCorrespondValues
import Definitions.hex_59.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationSeriesTermsNestStatement
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOfBaseChange
import Definitions.hex_d8.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionTowerRecognition
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_61.hex_ad.Thm_GlobalTheory_Ex_GtValues_points_correspond
import Theorems.hex_19.hex_08.Thm_GlobalTheory_PerfectPairing_Val_exists
import Theorems.hex_7e.hex_62.Thm_GlobalTheory_SecRingIso_FnCorresp_exists
import Theorems.hex_6e.hex_79.Thm_GlobalTheory_TauTwist_QkRel_qkAdd
import Theorems.hex_48.hex_b4.Thm_GlobalTheory_ZH_SecValue_ValM_exists
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.Recog
open GlobalTheory.Ex GlobalTheory.TorusExt GlobalTheory.SeriesCompare GlobalTheory.IndefiniteRowSideFullHecke.ThetaTowerRecognition
attribute [local instance] gtGroup
variable {W : Type} [CommRing W] [IsDomain W] {D D' : DegPre W} (he : D.PsiEven) (hb : D.TauBimult)
  (he' : D'.PsiEven) (hb' : D'.TauBimult) {A : PolAV (Sp (FractionRing W))} {C : Type} [Field C] [IsAlgClosed C]
  [Algebra (FractionRing W) C] {N N' : NumD C} (ν : NumOf D C N) (ν' : NumOf D' C N')
include he
namespace GlobalTheory.Mum.Recog
theorem _root_.solution {k : ℕ} {p p' : QkPt D C k} {q q' : N.QT k} (h : ν.QPt p q) (h' : ν.QPt p' q') :
    ν.QPt (qkAdd hb p p') (q * q') := by
  have H := GlobalTheory.Ex.GtValues.points_correspond W D he hb C N ν
  refine ⟨?_, ?_⟩
  · show ν.eX (q.1.1.toAdd + q'.1.1.toAdd) = p.y + p'.y
    rw [map_add, h.1, h'.1]
  · obtain ⟨c, hc⟩ := (H.1 (qkAdd hb p p').g).exists
    have := (H.2.2.1 p.g p'.g _ _ _ _ h.2 h'.2 hc).1 ((isAdd_iff_eq _ _ _).2 rfl)
    rw [this] at hc
    exact hc
end GlobalTheory.Mum.Recog
