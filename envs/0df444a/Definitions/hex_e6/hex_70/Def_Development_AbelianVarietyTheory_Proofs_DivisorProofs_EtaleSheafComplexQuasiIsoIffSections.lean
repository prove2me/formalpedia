-- Prove2me | Definitions.hex_e6.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafComplexQuasiIsoIffSections
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafComplexQuasiIsoIffSections
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T20:52:42.245156+00:00
-- url     : https://prove2.me/theorems/e670dad1-5622-5362-99a8-93e6fa2c1c15
-- title:
--   Etale Sheaf Complex Quasi Iso Iff Sections
-- statement:
--   Definitions and structural lemmas for Etale Sheaf Complex Quasi Iso Iff Sections, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleSheafComplexQuasiIsoIffSections.lean

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_4b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafShortComplexExactIffLocallyStatement
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRulesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
namespace GlobalTheory.EtC.QisSec
variable {R : Type} [CommRing R]
abbrev secF (U : Scheme.{0}) : Shv R ⥤ ModuleCat.{1} (ULift.{1} R) :=
  sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op U)
section Cone
variable {K L : Cx R} (f : K ⟶ L) {U : Scheme.{0}}
end Cone
section Main
variable {K L : Cx R} (f : K ⟶ L)
end Main
end GlobalTheory.EtC.QisSec
namespace GlobalTheory.EtC
end GlobalTheory.EtC


