-- Prove2me | Definitions.hex_29.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelRegionNormBound
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelRegionNormBound
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T04:18:35.893081+00:00
-- url     : https://prove2.me/theorems/296a5846-9fed-44ca-acac-55d7e1b98bee
-- title:
--   Siegel Region Norm Bound
-- statement:
--   Definitions and structural lemmas for Siegel Region Norm Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SiegelRegionNormBound.lean

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_9e.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormLowerLe
import Definitions.hex_c6.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsLowerUnitriangularMulUpperTriangular
import Definitions.hex_ac.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LeadingMinorInvariant
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_7e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImportsBisMore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.LeadingMinorInv
open scoped InnerProductSpace
noncomputable section
namespace GlobalTheory.SgInf.FrameBound
def mnr {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ) (l : Fin n) : ℂ :=
  (Z.submatrix (Fin.castLE (Nat.succ_le_of_lt l.isLt)) (Fin.castLE (Nat.succ_le_of_lt l.isLt))).det
variable {k r : ℕ}
end GlobalTheory.SgInf.FrameBound
namespace GlobalTheory.SgInf
open FrameBound
end GlobalTheory.SgInf


