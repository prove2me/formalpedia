-- Prove2me | Definitions.hex_af.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjTransposeSignFormDiagEqSignedSumCol
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjTransposeSignFormDiagEqSignedSumCol
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T21:13:49.331221+00:00
-- url     : https://prove2.me/theorems/af8b3b25-6d95-5077-a8e9-3d8e21306250
-- title:
--   Conj Transpose Sign Form Diag Eq Signed Sum Col
-- statement:
--   Definitions and structural lemmas for Conj Transpose Sign Form Diag Eq Signed Sum Col, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjTransposeSignFormDiagEqSignedSumCol.lean

import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Mathlib
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_45.hex_c2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_KoszulLowersPower
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
section
noncomputable section
open Formalism.REAL (UJ KG toM)
open GlobalTheory.PsCo.Pc1 (rM Mode)
namespace GlobalTheory.PsCo.PcdConjLow
open Matrix
variable {n : ℕ} {ε : Fin n → Bool}
end GlobalTheory.PsCo.PcdConjLow
end
end
section
noncomputable section
open Formalism.REAL (UJ KG toM Jm Kset inUJ)
open GlobalTheory.PsCo.Pc1 (rM Mode)
open scoped Matrix
namespace GlobalTheory.PsCo.PcdConjLow
variable {n : ℕ} {ε : Fin n → Bool}
end GlobalTheory.PsCo.PcdConjLow
end
end
section
noncomputable section
open scoped Matrix
open Formalism.REAL (UJ KG toM)
open GlobalTheory.PsCo.Pc1 (rM Mode)
namespace GlobalTheory.PsCo.PcdConjLow
namespace C3
variable {n : ℕ} {ε : Fin n → Bool}
def sg (ε : Fin n → Bool) (i : Fin n) : ℝ := if ε i then 1 else -1
end C3
variable {n : ℕ} {ε : Fin n → Bool}
end GlobalTheory.PsCo.PcdConjLow
end
end
section
noncomputable section
open Formalism.REAL (UJ KG toM)
namespace GlobalTheory.PsCo.PcdConjLow
end GlobalTheory.PsCo.PcdConjLow
end
end
section
noncomputable section
open Formalism.REAL (UJ KG toM)
open GlobalTheory.PsCo.Pc1 (rM)
namespace GlobalTheory.PsCo.Pcd
end GlobalTheory.PsCo.Pcd
end
end


