-- Prove2me | Definitions.hex_de.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_InducedFlagCondition
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_InducedFlagCondition
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T14:38:08.290674+00:00
-- url     : https://prove2.me/theorems/de3d60f4-eaee-51d1-8638-e3f44262634f
-- title:
--   Induced Flag Condition
-- statement:
--   Definitions and structural lemmas for Induced Flag Condition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/InducedFlagCondition.lean

import Definitions.hex_2f.hex_c3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_QuadraticSplitting_QuadSplit
import Definitions.hex_98.hex_da.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_MixStableLineLocal
import Definitions.hex_e7.hex_49.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_MixFlagExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws UpperTheory.V.Sd UpperTheory.V.Sd.S2
open scoped Matrix Pointwise
section
variable {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime]
end


