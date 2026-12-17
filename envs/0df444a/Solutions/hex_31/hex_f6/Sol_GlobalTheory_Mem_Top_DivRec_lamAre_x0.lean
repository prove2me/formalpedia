-- Prove2me | solution 1 for GlobalTheory.Mem.Top.DivRec.lamAre_x0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:07:07.588737+00:00
-- url     : https://prove2.me/submissions/1ea2e81c-5f79-4c02-bdb3-a55cdd83ed26

import Mathlib
import Definitions.hex_a2.hex_2d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__IsPrincipalMapOfAlgHom_99e15ce9d6e304c2
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_1e.hex_aa.Def_Development_AbelianVarietyTheory_PublishedTheorems_WeberRayClassFields_WeberRayFieldSt
import Definitions.hex_f0.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ThetaChr
import Definitions.hex_a0.hex_68.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OverIx
import Definitions.hex_5b.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyFiniteTypeIndexOfRowsPos
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_50.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RamifiedRationalPrimesOfTupleBaseTupleEqEmpty
import Definitions.hex_79.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToIntBijective
import Definitions.hex_14.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MapSeqIndAll
import Definitions.hex_11.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TupPinsOfMuIs
import Definitions.hex_f9.hex_6f.Def_Formalism_LocalRingCardinality_SpanPowerMembership_DivXExample
import Definitions.hex_3c.hex_4b.Def_Formalism_LocalToGlobal_LatticeGeometry_Inhabited
import Definitions.hex_07.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_QpIsQpSet
import Definitions.hex_84.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TupPinsOfMuIsW
import Theorems.hex_98.hex_8e.Thm_GlobalTheory_Mem_Top_DivRec_lamAre_of_eq
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_7f.hex_e1.Thm_GlobalTheory_ShFam_SrcFam_pins


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.DivRec
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl
  NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {B : Base} {f : Fr B.toPre} {T : TwDat B}
namespace GlobalTheory.Mem.Top.DivRec
theorem _root_.solution {K : Ctx} {w : ColW B f T} {Z : w.Lt} {Wt : Set B.places.Pl} {p0 : BaseLevelRowSide (w.D Z)} (t : RowsT K w Z Wt p0) :
    LamAre t.r.Z (x0 t.r.Z t.r.z.pins t.r.intersectionNumber_baseChange) :=
  lamAre_of_eq t.r.Z t.r.intersectionNumber_baseChange _ rfl
end GlobalTheory.Mem.Top.DivRec
