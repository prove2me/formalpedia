-- Prove2me | Definitions.hex_36.hex_c3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_FrobDual
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_FrobDual
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T15:27:45.697145+00:00
-- url     : https://prove2.me/theorems/36c32a33-3e6f-52a7-804d-64003b9e4550
-- title:
--   Frob Dual
-- statement:
--   Definitions and structural lemmas for Frob Dual, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/HolomorphicIrreducibility/FrobDual.lean

import Definitions.hex_3b.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ShapeFacts
import Definitions.hex_53.hex_37.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_GalUnitary
import Definitions.hex_c4.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_BcPolar
import Definitions.hex_46.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PartsConj
import Definitions.hex_25.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyScaledInverse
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
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N Polynomial GlobalTheory.CuspRep GlobalTheory.HeckeGal
open GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.Bc UpperTheory.V.Published
open scoped Matrix


