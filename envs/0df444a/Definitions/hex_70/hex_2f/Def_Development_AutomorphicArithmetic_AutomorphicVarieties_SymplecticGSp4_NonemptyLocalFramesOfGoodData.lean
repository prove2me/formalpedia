-- Prove2me | Definitions.hex_70.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_NonemptyLocalFramesOfGoodData
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_NonemptyLocalFramesOfGoodData
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T14:08:44.023469+00:00
-- url     : https://prove2.me/theorems/702fdbd8-55af-5c43-83c5-81d039417872
-- title:
--   Nonempty Local Frames Of Good Data
-- statement:
--   Definitions and structural lemmas for Nonempty Local Frames Of Good Data, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/NonemptyLocalFramesOfGoodData.lean

import Definitions.hex_40.hex_9f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_ExDefs
import Definitions.hex_e1.hex_b4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_Descend
import Definitions.hex_28.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_LocCondQ
import Definitions.hex_b4.hex_29.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_FramedOrigin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement
namespace UpperTheory.V.GradeZeroInterpolatingElement.SymplecticFrames
open Matrix
section Form
variable {O R : Type} [CommRing O] [CommRing R] [Algebra O R]
end Form
end UpperTheory.V.GradeZeroInterpolatingElement.SymplecticFrames


