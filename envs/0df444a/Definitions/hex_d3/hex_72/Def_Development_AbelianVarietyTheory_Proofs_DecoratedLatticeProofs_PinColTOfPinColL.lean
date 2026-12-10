-- Prove2me | Definitions.hex_d3.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PinColTOfPinColL
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PinColTOfPinColL
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T16:54:02.364151+00:00
-- url     : https://prove2.me/theorems/d3725098-6fe0-5734-96c9-ea8651982f39
-- title:
--   Pin Col TOf Pin Col L
-- statement:
--   Definitions and structural lemmas for Pin Col TOf Pin Col L, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PinColTOfPinColL.lean

import Mathlib
import Definitions.hex_dd.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PinColL
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_a2.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CoeLatFrameOfEq
import Definitions.hex_5f.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnfoldingLevelsAndStepsHaarMeasuresExist
import Definitions.hex_6b.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CoCptOfIsAnisoOrPosDef
import Definitions.hex_36.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PsiTContinuous
import Definitions.hex_db.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsCompactGinfCOfOntoUni
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_a7.hex_4e.Thm_GlobalTheory_Unf_VolExist_nonempty_vol

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.L2.Ker
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.KJInf GlobalTheory.SeeSaw
open scoped TensorProduct Classical ComplexOrder
namespace GlobalTheory.AdForm.PinInhab
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def stdSp {D : D7} (V : HSp D) : DefSp V :=
  ⟨fun _ => 1, fun _ => 1, GlobalTheory.PlaceModel.latFrame V, (GlobalTheory.Unf.VolExist.nonempty_vol V).some⟩
variable {B : Base} {X : PreX B.toPre} {I : TC B X} {l : I.Laws} {Z : TC.Later B (I.cols l)} {u : B.Word} {a : I.ι}
end GlobalTheory.AdForm.PinInhab


