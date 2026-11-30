-- Prove2me | Definitions.hex_ab.hex_3b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_RootMapRoot
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_RootMapRoot
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T15:50:20.231539+00:00
-- url     : https://prove2.me/theorems/ab3b9fca-05dd-5c1b-a8c1-cc78b3ad4d78
-- title:
--   Root Map Root
-- statement:
--   Definitions and structural lemmas for Root Map Root, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/HermitianDescent/RootMapRoot.lean

import Definitions.hex_6b.hex_15.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_NormAlmostAll
import Definitions.hex_c3.hex_48.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_GalBase
import Definitions.hex_f9.hex_4b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_GalExt
import Definitions.hex_d1.hex_16.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_ConjSep
import Definitions.hex_95.hex_eb.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_RepNmSucc
import Definitions.hex_01.hex_41.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_NormProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial NumberField IsDedekindDomain
open scoped TensorProduct
namespace UpperTheory.ConvolutionTheory.D
noncomputable def rootMap {F : Type} [CommRing F] (p : F[X]) (R : Type) [CommRing R] [Algebra F R] (P : R[X])
    (hP : P = p.map (algebraMap F R)) : AdjoinRoot p →ₐ[F] AdjoinRoot P :=
  AdjoinRoot.liftAlgHom p (Algebra.ofId F _) (AdjoinRoot.root P) (by
    have := AdjoinRoot.eval₂_root P
    rw [hP, eval₂_map, ← hP] at this
    exact this)
end UpperTheory.ConvolutionTheory.D


