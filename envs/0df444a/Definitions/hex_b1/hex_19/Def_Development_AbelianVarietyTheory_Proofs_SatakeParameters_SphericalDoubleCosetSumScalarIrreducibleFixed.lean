-- Prove2me | Definitions.hex_b1.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalDoubleCosetSumScalarIrreducibleFixed
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalDoubleCosetSumScalarIrreducibleFixed
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T02:37:48.934928+00:00
-- url     : https://prove2.me/theorems/b1190637-e467-583e-b2ef-e44303dd7891
-- title:
--   Spherical Double Coset Sum Scalar Irreducible Fixed
-- statement:
--   Definitions and structural lemmas for Spherical Double Coset Sum Scalar Irreducible Fixed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SphericalDoubleCosetSumScalarIrreducibleFixed.lean

import Mathlib
import Definitions.hex_60.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlaceHeckeOperatorScalarOnSpherical
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain
noncomputable section
namespace GlobalTheory.HeckeScalarDC
open GlobalTheory.HeckeScalarSph
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
end GlobalTheory.HeckeScalarDC
end


