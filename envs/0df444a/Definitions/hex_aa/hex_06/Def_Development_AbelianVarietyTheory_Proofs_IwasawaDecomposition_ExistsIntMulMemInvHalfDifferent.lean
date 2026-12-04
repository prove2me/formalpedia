-- Prove2me | Definitions.hex_aa.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntMulMemInvHalfDifferent
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntMulMemInvHalfDifferent
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T12:00:45.383856+00:00
-- url     : https://prove2.me/theorems/aa06af97-6274-54e8-b401-39716f4bb102
-- title:
--   Exists Int Mul Mem Inv Half Different
-- statement:
--   Definitions and structural lemmas for Exists Int Mul Mem Inv Half Different, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIntMulMemInvHalfDifferent.lean

import Mathlib
import Definitions.hex_79.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsIntegralHalf
import Definitions.hex_a6.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyIsoKGStatement
import Definitions.hex_eb.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsComplexLinearExtensionOfTraceIsometryStatement
import Definitions.hex_bf.hex_74.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMatrixBasisLatticeUpToDenominatorNotMemStatement
import Definitions.hex_b3.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryMulIntegralAtSplitPrimeStatement
import Definitions.hex_6b.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SelfDualLatticeStandardAtRationalPrimeStatement
import Definitions.hex_0f.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimeOverSplitNotMemConjStatement
import Definitions.hex_77.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ComapSingleSpanAlgebraMapNumberFieldStatement
import Definitions.hex_db.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteExtensionCapitulationComplexStatement
import Definitions.hex_c5.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCurveLatticeStatement
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_GalTheta_IsTr_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Matrix
open scoped BigOperators
namespace AmbEx
variable {R : Ranks} (H : Host R)
def lat4 : Submodule (𝓞 H.K) (Fin 4 → H.E) :=
  Submodule.pi Set.univ fun _ => (H.AA0 : Submodule (𝓞 H.E) H.E).restrictScalars (𝓞 H.K)
def conjVec : Set (Tau R → H.E) := {v | ∃ a ∈ H.AA0, v = fun τ : Tau R => H.sigmaOf (τ : R.GG) a}
def ellE (τ : Tau R) : Submodule (𝓞 H.E) H.E :=
  letI : DecidableEq (Tau R) := fun a b => Classical.propDecidable (a = b)
  (Submodule.span (𝓞 H.E) (conjVec H)).comap (LinearMap.single (𝓞 H.E) (fun _ : Tau R => H.E) τ)
end AmbEx
end GlobalTheory.Mem.Col2
end


