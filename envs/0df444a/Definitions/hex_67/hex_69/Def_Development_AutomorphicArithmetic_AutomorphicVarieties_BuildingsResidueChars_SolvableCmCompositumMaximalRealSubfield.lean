-- Prove2me | Definitions.hex_67.hex_69.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_SolvableCmCompositumMaximalRealSubfield
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_SolvableCmCompositumMaximalRealSubfield
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T13:42:11.933994+00:00
-- url     : https://prove2.me/theorems/6769997d-619c-507f-aabe-afefab887dc6
-- title:
--   Solvable Cm Compositum Maximal Real Subfield
-- statement:
--   Definitions and structural lemmas for Solvable Cm Compositum Maximal Real Subfield, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/SolvableCmCompositumMaximalRealSubfield.lean

import Definitions.hex_de.hex_49.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SignAgreement_ExistsCompositumWithPrimeDegreeGalois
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


