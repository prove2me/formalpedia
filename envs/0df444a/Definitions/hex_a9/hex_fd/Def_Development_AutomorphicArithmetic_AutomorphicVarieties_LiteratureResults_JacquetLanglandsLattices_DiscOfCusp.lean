-- Prove2me | Definitions.hex_a9.hex_fd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_JacquetLanglandsLattices_DiscOfCusp
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_JacquetLanglandsLattices_DiscOfCusp
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T19:18:10.577263+00:00
-- url     : https://prove2.me/theorems/a9fd1312-8364-5b4f-a829-5d4745609531
-- title:
--   Disc Of Cusp
-- statement:
--   Definitions and structural lemmas for Disc Of Cusp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/JacquetLanglandsLattices/DiscOfCusp.lean

import Definitions.hex_98.hex_df.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LocF
import Definitions.hex_7f.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_JacquetLanglandsLattices_ExistsIntertwinerIff
import Definitions.hex_75.hex_35.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HermitianTwists_CentChar
import Definitions.hex_9a.hex_84.Def_GroundTheory_AutomorphicForms_ReductionIdele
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
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.BasicNotions GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Lit UpperTheory.V.Lit.JL


