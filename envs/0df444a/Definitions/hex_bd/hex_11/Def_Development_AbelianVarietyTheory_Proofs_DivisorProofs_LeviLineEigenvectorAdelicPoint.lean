-- Prove2me | Definitions.hex_bd.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviLineEigenvectorAdelicPoint
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviLineEigenvectorAdelicPoint
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T03:22:35.789345+00:00
-- url     : https://prove2.me/theorems/bd1131cf-19ad-530c-b624-c767ba06ac35
-- title:
--   Levi Line Eigenvector Adelic Point
-- statement:
--   Definitions and structural lemmas for Levi Line Eigenvector Adelic Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviLineEigenvectorAdelicPoint.lean

import Mathlib
import Definitions.hex_6d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixMulVecBasis
import Definitions.hex_71.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchUnipotentRadicalMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet
open GlobalTheory.Orb (archMat)
noncomputable section
namespace GlobalTheory.TorFin
end GlobalTheory.TorFin


