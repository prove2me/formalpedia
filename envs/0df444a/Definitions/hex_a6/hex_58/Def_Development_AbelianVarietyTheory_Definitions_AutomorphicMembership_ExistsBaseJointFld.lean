-- Prove2me | Definitions.hex_a6.hex_58.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsBaseJointFld
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsBaseJointFld
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T08:20:12.197485+00:00
-- url     : https://prove2.me/theorems/a658403f-f3a6-5a27-9433-774b69444b7f
-- title:
--   Exists Base Joint Fld
-- statement:
--   Definitions and structural lemmas for Exists Base Joint Fld, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsBaseJointFld.lean

import Mathlib
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_ff.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToMapSurj
import Definitions.hex_a8.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResCharConj
import Definitions.hex_8d.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsResidueCharPow
import Definitions.hex_42.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPreHasLetters
import Definitions.hex_33.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDiagSpacesOfCh
import Definitions.hex_5b.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsRichSmall
import Definitions.hex_ac.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsBaseOfRich
import Definitions.hex_fe.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_JointQOfSmallField
import Theorems.hex_32.hex_1a.Thm_GlobalTheory_EX_Pt_Same_refl
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Mem.Top.Inh
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.FrobeniusOrbits Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem NumberField IsDedekindDomain
def colsTw (B : Base) (f : Fr B.toPre) (T : TwDat B) : Cols B :=
  { ColsModel.cols B with
    Tup := T.set f
    mu0 := ⟨1, .inl (.inl rfl)⟩
    muStar := ⟨f.del, .inl (.inr (.inl rfl))⟩
    muStar' := ⟨f.del', .inl (.inr (.inr rfl))⟩
    chTw := fun u _ => ColsModel.ch B.toPre u
    memberColumns_twistedChain_base := fun _ => rfl
    e0Tw := fun _ _ => LinearEquiv.refl ℂ _
    PTw := fun u _ => (ColsModel.member B.toPre u).P }
end GlobalTheory.Mem.Top.Inh
end


