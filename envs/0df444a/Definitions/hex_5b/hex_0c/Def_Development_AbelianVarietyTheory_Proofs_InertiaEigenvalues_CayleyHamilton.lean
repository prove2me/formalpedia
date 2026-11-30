-- Prove2me | Definitions.hex_5b.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CayleyHamilton
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CayleyHamilton
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T12:03:36.762215+00:00
-- url     : https://prove2.me/theorems/5b0c9cb9-57b5-4788-912e-5472934129af
-- title:
--   Cayley Hamilton
-- statement:
--   Definitions and structural lemmas for Cayley Hamilton, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CayleyHamilton.lean

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_ae.hex_23.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPsCharOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.N GlobalTheory.PsChar
namespace GlobalTheory.PsChar
open Polynomial
end GlobalTheory.PsChar


