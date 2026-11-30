-- Prove2me | Definitions.hex_1c.hex_8a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_AdNormOne
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_AdNormOne
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T09:25:24.302209+00:00
-- url     : https://prove2.me/theorems/1c8a0f09-3d54-4bbe-bb3d-ca4a794c7f11
-- title:
--   Ad Norm One
-- statement:
--   Definitions and structural lemmas for Ad Norm One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/AdNormOne.lean

import Definitions.hex_ee.hex_a2.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Height
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_a1.hex_88.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTransport
import Definitions.hex_3f.hex_a2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_AdBasic
import Theorems.hex_0d.hex_43.Thm_Formalism_L2_Host_CT_plMap_plMap_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GroundTheory.Automorphic GroundTheory.Automorphic.Reduction Formalism.L2.Host
open scoped NumberField.AdeleRing
def infPerm {K : Type} [Field K] [NumberField K] (j : K ≃+* K) : InfinitePlace K ≃ InfinitePlace K where
  toFun u := u.comap j.toRingHom
  invFun u := u.comap j.symm.toRingHom
  left_inv u := by
    ext x
    show u (j (j.symm x)) = u x
    rw [RingEquiv.apply_symm_apply]
  right_inv u := by
    ext x
    show u (j.symm (j x)) = u x
    rw [RingEquiv.symm_apply_apply]
def finPerm {K : Type} [Field K] [NumberField K] (j : K ≃+* K) :
    HeightOneSpectrum (𝓞 K) ≃ HeightOneSpectrum (𝓞 K) where
  toFun v := CT.plMap j.symm v
  invFun v := CT.plMap j v
  left_inv v := CT.plMap_plMap_symm j v
  right_inv v := CT.plMap_symm_plMap j v


