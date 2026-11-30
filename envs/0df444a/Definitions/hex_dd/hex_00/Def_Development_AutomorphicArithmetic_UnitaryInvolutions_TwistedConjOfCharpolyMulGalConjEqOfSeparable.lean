-- Prove2me | Definitions.hex_dd.hex_00.Def_Development_AutomorphicArithmetic_UnitaryInvolutions_TwistedConjOfCharpolyMulGalConjEqOfSeparable
-- name    : Development_AutomorphicArithmetic_UnitaryInvolutions_TwistedConjOfCharpolyMulGalConjEqOfSeparable
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T17:39:02.364919+00:00
-- url     : https://prove2.me/theorems/dd00cddb-ec49-5f95-a138-07fec3a83997
-- title:
--   Twisted Conj Of Charpoly Mul Gal Conj Eq Of Separable
-- statement:
--   Definitions and structural lemmas for Twisted Conj Of Charpoly Mul Gal Conj Eq Of Separable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/UnitaryInvolutions/TwistedConjOfCharpolyMulGalConjEqOfSeparable.lean

import Definitions.hex_81.hex_5b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_UniformExportStatement
import Definitions.hex_4b.hex_40.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_ModelEx
import Definitions.hex_64.hex_0e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_ReflectCpInv
import Definitions.hex_e9.hex_8d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_TBase
import Definitions.hex_0b.hex_dd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_TClass
import Definitions.hex_72.hex_87.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_ThInvVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial
open scoped TensorProduct
namespace UpperTheory.ConvolutionTheory.D
section
variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R] {n : ℕ}
end
end UpperTheory.ConvolutionTheory.D


