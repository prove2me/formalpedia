-- Prove2me | Definitions.hex_e5.hex_52.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_UpperHalfPlaneCoordinatesProof
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_UpperHalfPlaneCoordinatesProof
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T10:56:31.084931+00:00
-- url     : https://prove2.me/theorems/e55291fa-df78-4a3d-8284-84327d2256f8
-- title:
--   Upper Half Plane Coordinates Proof
-- statement:
--   Definitions and structural lemmas for Upper Half Plane Coordinates Proof, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/UpperHalfPlaneCoordinatesProof.lean

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace UpperTheory.Esk.UpperHalfPlaneCoordinates
def Ψ (x y : ℝ) : ℂ := (y : ℂ) * (x + Complex.I)
def ν0 : Measure P := Measure.comap Subtype.val volume
end UpperTheory.Esk.UpperHalfPlaneCoordinates


