-- Prove2me | Definitions.hex_3a.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_UpperTriangularPlaces_NormalValuationBounds_ExistsNormal
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_UpperTriangularPlaces_NormalValuationBounds_ExistsNormal
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-19T02:16:09.672823+00:00
-- url     : https://prove2.me/theorems/3adb6256-762e-5a23-8453-ca93590a2e6c
-- title:
--   Exists Normal
-- statement:
--   Definitions and structural lemmas for Exists Normal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/UpperTriangularPlaces/NormalValuationBounds/ExistsNormal.lean

import Definitions.hex_a3.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_UpperTriangularPlaces_PtLawsOf
import Theorems.hex_eb.hex_86.Thm_Formalism_FourierDecayAlt_P_Qx3_tri
import Theorems.hex_e1.hex_f0.Thm_Formalism_L2_SG_Pf_IdBlocks2_Conj_tri
import Theorems.hex_c7.hex_0d.Thm_Formalism_L2_SG_Pf_NcVal_VolOrdW_tri
import Theorems.hex_72.hex_c4.Thm_GlobalTheory_BesselChar_StrictUp_tri
import Theorems.hex_9b.hex_5e.Thm_GlobalTheory_NormSum_Denom_InCodiff_gal
import Theorems.hex_c5.hex_4c.Thm_GlobalTheory_Pst_NoLog_IsLogP_gal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws GlobalTheory.GalOfCusp UpperTheory.V.Z.Win
namespace UpperTheory.V.Keep
section tri
variable {k : Type} [Field k]
end tri
section gal
variable {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
end gal
end UpperTheory.V.Keep


