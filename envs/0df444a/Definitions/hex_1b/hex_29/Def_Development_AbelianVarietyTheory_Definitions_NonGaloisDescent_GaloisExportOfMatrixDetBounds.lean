-- Prove2me | Definitions.hex_1b.hex_29.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisExportOfMatrixDetBounds
-- name    : Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisExportOfMatrixDetBounds
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T21:33:29.077598+00:00
-- url     : https://prove2.me/theorems/1b2997c6-774c-4a23-be00-da4a6ab6871d
-- title:
--   Galois Export Of Matrix Det Bounds
-- statement:
--   Definitions and structural lemmas for Galois Export Of Matrix Det Bounds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/GaloisExportOfMatrixDetBounds.lean

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen
open scoped ENNReal TensorProduct
namespace GlobalTheory.TwSys.Test
section Ord
variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
end Ord
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
end GlobalTheory.TwSys.Test
end


