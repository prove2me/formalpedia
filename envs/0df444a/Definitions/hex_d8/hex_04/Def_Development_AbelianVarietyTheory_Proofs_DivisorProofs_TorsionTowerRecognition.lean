-- Prove2me | Definitions.hex_d8.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionTowerRecognition
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionTowerRecognition
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:13:59.771561+00:00
-- url     : https://prove2.me/theorems/d8043500-8d5c-502f-bb7c-6963151e2822
-- title:
--   Torsion Tower Recognition
-- statement:
--   Definitions and structural lemmas for Torsion Tower Recognition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionTowerRecognition.lean

import Mathlib
import Definitions.hex_a0.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilIsIffPull
import Definitions.hex_ff.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionLabelSystemsSeriesScalarIndependentOfLeve
import Definitions.hex_8c.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionPairingValuesOfFamiliesValues
import Definitions.hex_96.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusTorsionPointsCorrespondValues
import Definitions.hex_59.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationSeriesTermsNestStatement
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOfBaseChange
import Theorems.hex_bf.hex_ce.Thm_GlobalTheory_SectionCount_PolyHom_sq
import Theorems.hex_72.hex_96.Thm_GlobalTheory_ThetaModelGroup_IsLevel_sq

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
namespace GlobalTheory.Mum.Recog
open GlobalTheory.Ex GlobalTheory.TorusExt GlobalTheory.SeriesCompare GlobalTheory.IndefiniteRowSideFullHecke.ThetaTowerRecognition
section Nest
variable {O : Type} [CommRing O] [TopologicalSpace O] (N : NumD O)
end Nest
section Scalar
variable {C : Type} [NormedField C] {N N' : NumD C} {n : ℕ}
end Scalar
section Tower
attribute [local instance] gtGroup
variable {W : Type} [CommRing W] [IsDomain W] {D D' : DegPre W} (he : D.PsiEven) (hb : D.TauBimult)
  (he' : D'.PsiEven) (hb' : D'.TauBimult) {A : PolAV (Sp (FractionRing W))} {C : Type} [Field C] [IsAlgClosed C]
  [Algebra (FractionRing W) C] {N N' : NumD C} (ν : NumOf D C N) (ν' : NumOf D' C N')
end Tower
section Rec
attribute [local instance] gtGroup
def upQ {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
    (hb : D.TauBimult) {k : ℕ} (p : QkPt D F k) : QkPt D F (k ^ 2) :=
  qkMk hb (k • p.y) p.g (by rw [sq, mul_nsmul, qk_nsmul hb p, map_nsmul])
end Rec
end GlobalTheory.Mum.Recog


