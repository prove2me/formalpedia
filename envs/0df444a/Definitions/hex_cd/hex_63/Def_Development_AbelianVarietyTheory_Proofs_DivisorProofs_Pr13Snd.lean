-- Prove2me | Definitions.hex_cd.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Pr13Snd
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_Pr13Snd
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T18:46:56.613925+00:00
-- url     : https://prove2.me/theorems/cd63dd78-dabd-5e66-9e6b-4ef1d7d90205
-- title:
--   Pr13 Snd
-- statement:
--   Definitions and structural lemmas for Pr13 Snd, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/Pr13Snd.lean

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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.Et
noncomputable section
namespace GlobalTheory.Et.CovChar.Trip
variable {X Y : Scheme.{0}} (f : Y ⟶ X)
abbrev Tr : Scheme.{0} := pullback (pullback.snd f f) (pullback.fst f f)
def pr13 : Tr f ⟶ pullback f f :=
  pullback.lift (pullback.fst _ _ ≫ pullback.fst f f) (pullback.snd _ _ ≫ pullback.snd f f) (by
    simp only [Category.assoc]
    rw [pullback.condition (f := f) (g := f), pullback.condition_assoc, pullback.condition (f := f) (g := f)])
variable (R : Type) [CommRing R]
def d1 : (freeOn R).obj (pullback f f) ⟶ (freeOn R).obj Y :=
  (freeOn R).map (pullback.snd f f) - (freeOn R).map (pullback.fst f f)
def d2 : (freeOn R).obj (Tr f) ⟶ (freeOn R).obj (pullback f f) :=
  (freeOn R).map (pullback.snd _ _) - (freeOn R).map (pr13 f) + (freeOn R).map (pullback.fst _ _)
end GlobalTheory.Et.CovChar.Trip


