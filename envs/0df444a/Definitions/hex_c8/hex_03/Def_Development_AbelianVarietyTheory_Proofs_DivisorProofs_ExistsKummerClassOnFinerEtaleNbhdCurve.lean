-- Prove2me | Definitions.hex_c8.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKummerClassOnFinerEtaleNbhdCurve
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKummerClassOnFinerEtaleNbhdCurve
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T01:16:36.978764+00:00
-- url     : https://prove2.me/theorems/c8038e23-da0b-5244-a0f2-46b1512fd671
-- title:
--   Exists Kummer Class On Finer Etale Nbhd Curve
-- statement:
--   Definitions and structural lemmas for Exists Kummer Class On Finer Etale Nbhd Curve, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsKummerClassOnFinerEtaleNbhdCurve.lean

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_4c.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExcisionNbhdSelf
import Definitions.hex_8b.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitKummerEqOfPicardTorsionFreeStatement
import Definitions.hex_62.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyTwistedFilteredColimitContinuityStatement
import Definitions.hex_b9.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupChernKummerPullbackNaturalityStatement
import Definitions.hex_3f.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExcisionNbhdAwayOfIsUnitModStatement
import Definitions.hex_3e.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubsingletonPicEtaleLocalizationUnitsModuloStatement
import Definitions.hex_2b.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCohomologyClassDiesOnLocalizationAwayStatement
import Definitions.hex_e3.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitsLocalizationDescendAwayStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
noncomputable section
namespace GlobalTheory.EtC.KummerLoc
noncomputable abbrev gU (R : Type) [CommRing R] : Rˣ →* (Γ(Spec (CommRingCat.of R), ⊤))ˣ :=
  Units.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom.toMonoidHom
end GlobalTheory.EtC.KummerLoc
end


