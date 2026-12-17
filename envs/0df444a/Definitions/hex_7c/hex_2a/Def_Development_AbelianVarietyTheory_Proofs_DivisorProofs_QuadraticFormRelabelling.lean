-- Prove2me | Definitions.hex_7c.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadraticFormRelabelling
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadraticFormRelabelling
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T18:42:37.777494+00:00
-- url     : https://prove2.me/theorems/7c2a4de1-c572-5d71-8e22-33af7a1b0666
-- title:
--   Quadratic Form Relabelling
-- statement:
--   Definitions and structural lemmas for Quadratic Form Relabelling, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuadraticFormRelabelling.lean

import Mathlib
import Definitions.hex_66.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial
open Formalism.BasicNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad
set_option autoImplicit false
namespace GlobalTheory.RelabDR
variable {D : D7} (O : Setup D)
end GlobalTheory.RelabDR


