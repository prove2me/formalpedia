-- Prove2me | Definitions.hex_c1.hex_6a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_SchurExtension
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_SchurExtension
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T13:33:15.041129+00:00
-- url     : https://prove2.me/theorems/c16a7a29-65a2-5be5-8802-0b8d9981a312
-- title:
--   Schur Extension
-- statement:
--   Definitions and structural lemmas for Schur Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/SchurExtension.lean

import Definitions.hex_de.hex_49.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SignAgreement_ExistsCompositumWithPrimeDegreeGalois
import Definitions.hex_1d.hex_91.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SchurScalar
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N Polynomial GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.Bc UpperTheory.V.Published UpperTheory.V.Af.Sol


