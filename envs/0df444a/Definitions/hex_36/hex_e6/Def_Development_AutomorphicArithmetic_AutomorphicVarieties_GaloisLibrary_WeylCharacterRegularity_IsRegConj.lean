-- Prove2me | Definitions.hex_36.hex_e6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WeylCharacterRegularity_IsRegConj
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WeylCharacterRegularity_IsRegConj
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T10:35:16.838931+00:00
-- url     : https://prove2.me/theorems/36e6861c-de92-52ed-8dd6-45db9649aba3
-- title:
--   Is Reg Conj
-- statement:
--   Definitions and structural lemmas for Is Reg Conj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/WeylCharacterRegularity/IsRegConj.lean

import Mathlib
import Definitions.hex_b9.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WeylCharacterRegularity_AlgInfCharIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh Topology
namespace UpperTheory.V.WeylC
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
variable {T κ : Type} [Fintype T] [DecidableEq T] [Fintype κ] [DecidableEq κ]
end UpperTheory.V.WeylC


