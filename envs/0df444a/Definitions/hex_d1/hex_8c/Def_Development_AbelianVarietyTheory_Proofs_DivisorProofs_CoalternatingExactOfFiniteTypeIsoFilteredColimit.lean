-- Prove2me | Definitions.hex_d1.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoalternatingExactOfFiniteTypeIsoFilteredColimit
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoalternatingExactOfFiniteTypeIsoFilteredColimit
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T10:40:41.48216+00:00
-- url     : https://prove2.me/theorems/d18ce628-c557-5ce6-be41-633666dd4ba5
-- title:
--   Coalternating Exact Of Finite Type Iso Filtered Colimit
-- statement:
--   Definitions and structural lemmas for Coalternating Exact Of Finite Type Iso Filtered Colimit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoalternatingExactOfFiniteTypeIsoFilteredColimit.lean

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e2.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleFaithfullyFlatFilteredColimitFiniteTypeStatement
import Definitions.hex_4a.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsColimitLeftFuncAndCechConerveLevels
import Definitions.hex_10.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechConerveObjFiniteTypeInt
import Definitions.hex_6a.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WExactColimit
import Definitions.hex_67.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WExactCongr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
namespace GlobalTheory.EtC
noncomputable def coAugNat {J : Type} [SmallCategory J] (D : J ⥤ Arrow CommRingCat.{0}) :
    (D ⋙ Arrow.leftFunc) ⋙ CosimplicialObject.const CommRingCat.{0} ⟶ D ⋙ CosimplicialObject.cechConerve where
  app j := coAug (D.obj j).hom
  naturality i j f := by
    have h := (CosimplicialObject.augmentedCechConerve.map (D.map f)).w
    exact h
end GlobalTheory.EtC


