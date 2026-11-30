-- Prove2me | Definitions.hex_75.hex_12.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GlobalIndexFrameLogNorm
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_GlobalIndexFrameLogNorm
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T11:05:45.380145+00:00
-- url     : https://prove2.me/theorems/75126f7a-f6ac-5b49-8eaf-e25cb5170fa7
-- title:
--   Global Index Frame Log Norm
-- statement:
--   Definitions and structural lemmas for Global Index Frame Log Norm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GlobalIndexFrameLogNorm.lean

import Mathlib
import Definitions.hex_07.hex_11.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PlaceEqOneOfNotMem
import Definitions.hex_33.hex_81.Def_ReciprocityTheory_SemistableReduction_SemiDegBB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix IsDedekindDomain GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
namespace GlobalTheory.CompanionTheory.Ar.Cusp.GlobDet
section Index
variable {W : Type} [AddCommGroup W]
end Index
variable {L : Type} [Field L] [NumberField L] {n : ℕ}
noncomputable def mulVecHom (T : Matrix (Fin n) (Fin n) L) : (Fin n → L) →+ (Fin n → L) :=
  AddMonoidHom.mk' (fun x => T *ᵥ x) (Matrix.mulVec_add T)
end GlobalTheory.CompanionTheory.Ar.Cusp.GlobDet


