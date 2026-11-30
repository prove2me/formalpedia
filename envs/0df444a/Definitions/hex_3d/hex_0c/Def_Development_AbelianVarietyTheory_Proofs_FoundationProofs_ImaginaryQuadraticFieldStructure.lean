-- Prove2me | Definitions.hex_3d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ImaginaryQuadraticFieldStructure
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ImaginaryQuadraticFieldStructure
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:24:13.267243+00:00
-- url     : https://prove2.me/theorems/3d0c34b0-4adf-5d10-863d-0bed515d3017
-- title:
--   Imaginary Quadratic Field Structure
-- statement:
--   Definitions and structural lemmas for Imaginary Quadratic Field Structure, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ImaginaryQuadraticFieldStructure.lean

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_44.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableComb
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_02.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrthonormalTransitionDetMulConjEqOne
import Definitions.hex_c0.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RatOfImEqZero
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.GalTheta
open scoped BigOperators
noncomputable section
namespace GlobalTheory.FourCopies
variable (D : D7)
def cols (N : ℕ) : Fin (N + 3 * N) ≃ Fin 4 × Fin N :=
  (finCongr (by ring)).trans finProdFinEquiv.symm
def blocks {N N' : ℕ} (c : Fin 4 → ℚ) :
    Matrix (Fin N') (Fin N) D.host.E →ₗ[D.host.K] Matrix (Fin N') (Fin (N + 3 * N)) D.host.E where
  toFun v := fun i j => (c (cols N j).1 : D.host.E) * v i (cols N j).2
  map_add' v w := by
    funext i j
    exact mul_add _ _ _
  map_smul' a v := by
    funext i j
    exact mul_smul_comm a _ (v i (cols N j).2)
end GlobalTheory.FourCopies


