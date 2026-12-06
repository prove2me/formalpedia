-- Prove2me | Definitions.hex_1b.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetPositivePartKroneckerBlockUnitaryOrthonormal
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetPositivePartKroneckerBlockUnitaryOrthonormal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T20:50:43.979534+00:00
-- url     : https://prove2.me/theorems/1ba1b420-835c-5cad-9c4e-4cf36f4721cb
-- title:
--   Det Positive Part Kronecker Block Unitary Orthonormal
-- statement:
--   Definitions and structural lemmas for Det Positive Part Kronecker Block Unitary Orthonormal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DetPositivePartKroneckerBlockUnitaryOrthonormal.lean

import Mathlib
import Definitions.hex_e6.hex_b8.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HalfLinearCocycle
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_f9.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactSubgroupsActOnFockVectorsAllSignatures
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.IndefR.Datum Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting
namespace GlobalTheory.PlusDetONB
open GlobalTheory.CompactFockAction GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators
def sgnP {k : ℕ} (p : ℕ) : Fin k → Bool := fun a => decide (a.val < p)
end GlobalTheory.PlusDetONB


