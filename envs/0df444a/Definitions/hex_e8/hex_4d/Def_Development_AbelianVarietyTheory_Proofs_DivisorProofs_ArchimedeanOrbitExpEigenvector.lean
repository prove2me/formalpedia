-- Prove2me | Definitions.hex_e8.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanOrbitExpEigenvector
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanOrbitExpEigenvector
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T03:21:41.955713+00:00
-- url     : https://prove2.me/theorems/e84d23e3-392e-560b-9420-4da96260c107
-- title:
--   Archimedean Orbit Exp Eigenvector
-- statement:
--   Definitions and structural lemmas for Archimedean Orbit Exp Eigenvector, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanOrbitExpEigenvector.lean

import Mathlib
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_b1.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CcGASmoothAndRderMem
import Definitions.hex_c5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxCompactConjugate
import Definitions.hex_39.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordsSecondKindFormPreservingGroup
import Theorems.hex_9e.hex_b5.Thm_GlobalTheory_AutFunCompare_mat_extH
import Theorems.hex_57.hex_0c.Thm_GlobalTheory_AutFunCompare_sgW_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (tensNU tensNU_tmul extH)
open GlobalTheory.AutFunCompare (sgW sgW_mul mat_extH)
noncomputable section
namespace GlobalTheory.StabLine
end GlobalTheory.StabLine


