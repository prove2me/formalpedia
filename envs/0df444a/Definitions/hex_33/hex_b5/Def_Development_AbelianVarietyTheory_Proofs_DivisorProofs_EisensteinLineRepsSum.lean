-- Prove2me | Definitions.hex_33.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinLineRepsSum
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinLineRepsSum
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-08T03:14:30.327979+00:00
-- url     : https://prove2.me/theorems/33b584e1-ed9d-5557-a16e-7c8aad93a581
-- title:
--   Eisenstein Line Reps Sum
-- statement:
--   Definitions and structural lemmas for Eisenstein Line Reps Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisensteinLineRepsSum.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_74.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaHeightAdaptedLatticeStatement
import Definitions.hex_ce.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinHeightSmulInvariantStatement
import Definitions.hex_a2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameLatticeAdaptedBasisStatement
import Definitions.hex_1b.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaHeightAdaptedStatement
import Definitions.hex_91.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameLineCosetRepresentativesStatement
import Definitions.hex_9a.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicLineCosetRepresentativesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
noncomputable section
namespace GlobalTheory.EisMidHt
end GlobalTheory.EisMidHt
end


