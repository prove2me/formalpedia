-- Prove2me | Definitions.hex_93.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharpolyOfPowerTraces
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharpolyOfPowerTraces
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T12:49:20.459114+00:00
-- url     : https://prove2.me/theorems/9339c478-0bd0-4f09-8330-d696a4a144fb
-- title:
--   Charpoly Of Power Traces
-- statement:
--   Definitions and structural lemmas for Charpoly Of Power Traces, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CharpolyOfPowerTraces.lean

import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic
import Definitions.hex_ae.hex_23.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPsCharOne
import Definitions.hex_2c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteSemisimple
import Definitions.hex_25.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_RootsCharpolyPowEqMapPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.N GlobalTheory.Cong GlobalTheory.PsChar
namespace GlobalTheory.CharpolyNewton
open Polynomial Finset
variable {k : Type} [Field k]
end GlobalTheory.CharpolyNewton


