-- Prove2me | Definitions.hex_b4.hex_ae.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_CharacteristicPolynomials_PolNorm
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_CharacteristicPolynomials_PolNorm
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T13:58:10.28311+00:00
-- url     : https://prove2.me/theorems/b4aeb7d6-aed1-5820-9c97-7b4a79d9dc75
-- title:
--   Pol Norm
-- statement:
--   Definitions and structural lemmas for Pol Norm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/CharacteristicPolynomials/PolNorm.lean

import Definitions.hex_0f.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_EigenbasisLifts_IsTanZero
import Definitions.hex_f8.hex_46.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PairedDualFirstOrderDualMatrixSpace
import Theorems.hex_c2.hex_61.Thm_Formalism_FourierDecayAlt_P_G3_aux
import Theorems.hex_e6.hex_c2.Thm_GlobalTheory_KS_InvField_aux
import Theorems.hex_68.hex_06.Thm_GlobalTheory_SatLin_aux

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing Polynomial Matrix UpperTheory.V UpperTheory.V.HV UpperTheory.V.Alg GlobalTheory.GalOfCusp
section aux
variable {G K V : Type} [Group G] [Field K] [CharZero K] [AddCommGroup V] [Module K V]
end aux


