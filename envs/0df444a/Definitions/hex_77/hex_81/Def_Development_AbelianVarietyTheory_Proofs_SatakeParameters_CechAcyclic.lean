-- Prove2me | Definitions.hex_77.hex_81.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CechAcyclic
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_CechAcyclic
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T18:46:59.892591+00:00
-- url     : https://prove2.me/theorems/7781c811-ab97-5991-a150-9416d8b941a3
-- title:
--   Cech Acyclic
-- statement:
--   Definitions and structural lemmas for Cech Acyclic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CechAcyclic.lean

import Mathlib
import Definitions.hex_d9.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMatrixForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
namespace GlobalTheory.Et
abbrev toAb {R : Type} [CommRing R] (F : Shv R) : Scheme.{0}ᵒᵖ ⥤ AddCommGrpCat.{1} :=
  F.obj ⋙ forget₂ (ModuleCat.{1} (ULift.{1} R)) AddCommGrpCat.{1}
def cechComplex (P : Scheme.{0}ᵒᵖ ⥤ AddCommGrpCat.{1}) {U V : Scheme.{0}} (π : V ⟶ U) :
    CochainComplex AddCommGrpCat.{1} ℕ :=
  (AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{1}).obj ((Arrow.mk π).cechNerve.rightOp ⋙ P)
def CechAcyclic (P : Scheme.{0}ᵒᵖ ⥤ AddCommGrpCat.{1}) {U V : Scheme.{0}} (π : V ⟶ U) : Prop :=
  ∀ n : ℕ, (cechComplex P π).ExactAt (n + 1)
end GlobalTheory.Et
end


