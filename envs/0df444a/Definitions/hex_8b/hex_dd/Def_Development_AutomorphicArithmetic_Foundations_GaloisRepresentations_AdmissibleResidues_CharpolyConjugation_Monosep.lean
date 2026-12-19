-- Prove2me | Definitions.hex_8b.hex_dd.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_CharpolyConjugation_Monosep
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_CharpolyConjugation_Monosep
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T18:00:47.856156+00:00
-- url     : https://prove2.me/theorems/8bdd34b2-2a18-5fda-81a1-a01713d6dda2
-- title:
--   Monosep
-- statement:
--   Definitions and structural lemmas for Monosep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AdmissibleResidues/CharpolyConjugation/Monosep.lean

import Definitions.hex_e3.hex_87.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_RW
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
open NumberField IsDedekindDomain Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial GlobalTheory GlobalTheory.WeilDeligne GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.Sd UpperTheory.GalN.V


