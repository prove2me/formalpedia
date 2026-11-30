-- Prove2me | Definitions.hex_1e.hex_ec.Def_Development_AutomorphicArithmetic_BlowupCategories_AffC
-- name    : Development_AutomorphicArithmetic_BlowupCategories_AffC
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T19:39:04.94044+00:00
-- url     : https://prove2.me/theorems/1eec6f77-808d-5cdc-9dba-53be788a885f
-- title:
--   Aff C
-- statement:
--   Definitions and structural lemmas for Aff C, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/BlowupCategories/AffC.lean

import Definitions.hex_33.hex_c3.Def_Development_AutomorphicArithmetic_BlowupCategories_SpanScale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC UpperTheory.Pbf
namespace UpperTheory.Blow
def affD : CommRingCat.{0} ⥤ Type where
  obj A := A
  map f := TypeCat.ofHom f.hom
  map_id _ := rfl
  map_comp _ _ := rfl
def affC : Act where
  D := affD
  G := (Functor.const _).obj (GrpCat.of PUnit.{1})
  smul _ _ x := x
  one_smul _ _ := rfl
  mul_smul _ _ _ _ := rfl
  nat _ _ _ := rfl
end UpperTheory.Blow
end


