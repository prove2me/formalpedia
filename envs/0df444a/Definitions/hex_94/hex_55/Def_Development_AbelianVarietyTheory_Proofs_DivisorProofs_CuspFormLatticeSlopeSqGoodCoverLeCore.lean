-- Prove2me | Definitions.hex_94.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormLatticeSlopeSqGoodCoverLeCore
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormLatticeSlopeSqGoodCoverLeCore
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T16:09:21.044711+00:00
-- url     : https://prove2.me/theorems/94559bf4-ac2f-52bc-94e9-fd3fdac01e9b
-- title:
--   Cusp Form Lattice Slope Sq Good Cover Le Core
-- statement:
--   Definitions and structural lemmas for Cusp Form Lattice Slope Sq Good Cover Le Core, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspFormLatticeSlopeSqGoodCoverLeCore.lean

import Mathlib
import Definitions.hex_70.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormNegCmConstantEqAtAllEmbeddings
import Definitions.hex_32.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeSqSubLeOfDifferentSmul
import Definitions.hex_52.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCoverCuspFormPullbackInjectiveDescentStatement
import Definitions.hex_a7.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalLevelLiftModuliLawsOfCoreStatement
import Definitions.hex_d4.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeepLevelCoverPrincipalLevelLawsGaloisStatement
import Definitions.hex_7b.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueCuspFormPullbackGoodCoverStatement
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
open NumberField Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CovTop GlobalTheory.LevGeo GlobalTheory.LevPull GlobalTheory.FieldBC
noncomputable section
namespace GlobalTheory.CoreRing
end GlobalTheory.CoreRing


