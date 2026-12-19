-- Prove2me | Definitions.hex_6e.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HermitianTwists_SatHerm
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HermitianTwists_SatHerm
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T17:50:13.079813+00:00
-- url     : https://prove2.me/theorems/6ee71367-db02-5358-8609-d0272122823c
-- title:
--   Sat Herm
-- statement:
--   Definitions and structural lemmas for Sat Herm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/HermitianTwists/SatHerm.lean

import Definitions.hex_70.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HermitianTwists_RepNewformOf
import Definitions.hex_a7.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HeckeAdjoints_SatConj
import Definitions.hex_8c.hex_4c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_UOfSat
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Host Formalism.ConjugateSelfDual UpperTheory.V UpperTheory.V.TR UpperTheory.V.Sd UpperTheory.V.Af.Gk GlobalTheory.LFun


