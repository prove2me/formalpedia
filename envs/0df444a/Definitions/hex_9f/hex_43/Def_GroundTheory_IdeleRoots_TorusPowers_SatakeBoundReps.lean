-- Prove2me | Definitions.hex_9f.hex_43.Def_GroundTheory_IdeleRoots_TorusPowers_SatakeBoundReps
-- name    : GroundTheory_IdeleRoots_TorusPowers_SatakeBoundReps
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-30T15:34:20.559435+00:00
-- url     : https://prove2.me/theorems/9f433a51-3fd3-574d-bdc7-fdbaac5f9d2c
-- title:
--   Satake Bound Reps
-- statement:
--   Definitions and structural lemmas for Satake Bound Reps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/IdeleRoots/TorusPowers/SatakeBoundReps.lean

import Mathlib
import Definitions.hex_b0.hex_17.Def_Formalism_UnipotentAdelicQuotients_ThmBInSatake
import Definitions.hex_dc.hex_5b.Def_GroundTheory_IdeleRoots_TorusPowers_SatakeBoundGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.BlockD
namespace SatakeBound
open HeckeCharacterZeroLocus.ThmBIn
section Group
variable {G : Type} [Group G] {K : Subgroup G} {α : G} {R : Finset G}
end Group
open GroundTheory.Automorphic GroundTheory.Automorphic.Spherical GLnLocal Iwasawa Finset Matrix
open scoped ValuativeRel
attribute [local instance] GroundTheory.Automorphic.Spherical.fintypeResidue
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
def reps (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (n r : ℕ) : Finset (GL (Fin n) F) :=
  open Classical in (powersetCard r (univ : Finset (Fin n))).biUnion fun S => univ.image (gMat S)
end SatakeBound
end GroundTheory.BlockD


