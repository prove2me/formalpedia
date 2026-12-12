-- Prove2me | Definitions.hex_e6.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PenultimateChartLocalGroupMemNearLevelSet
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PenultimateChartLocalGroupMemNearLevelSet
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T07:29:58.878418+00:00
-- url     : https://prove2.me/theorems/e665b268-18a6-5df9-91ea-93ed78c2a9ef
-- title:
--   Penultimate Chart Local Group Mem Near Level Set
-- statement:
--   Definitions and structural lemmas for Penultimate Chart Local Group Mem Near Level Set, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PenultimateChartLocalGroupMemNearLevelSet.lean

import Mathlib
import Definitions.hex_a9.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartWiden
import Definitions.hex_d6.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValLtOfRedM
import Definitions.hex_5f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsInvOne
import Definitions.hex_c6.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NearPair
import Definitions.hex_89.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelElementSameCharacterNearBad
import Definitions.hex_04.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelElementAtBadPrimesIntegralAndNearStatement
import Definitions.hex_57.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicMatrixCongruenceMoveRationalFrameStatement
import Definitions.hex_cb.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StdPointMatrixAndInverseIntegralAtEveryPrimeStatement
import Definitions.hex_84.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMiddleStepLevelInverseLiftsStatement
import Definitions.hex_7f.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicMatrixCongruenceBadPrimeIffCompletionStatement
import Definitions.hex_22.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartPointsFramesCongrAwayFromBadPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.AdT Matrix
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.Mem.Col2.QChi.NearLev
def triv {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
    {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))} (S : StepLevel F E σ J T f bad) :
    StepLevel F E σ J T f bad :=
  { S with chi := 1, chi_triv := fun _ _ => rfl }
end GlobalTheory.Mem.Col2.QChi.NearLev
namespace GlobalTheory.Mem.Col2.QChi
end GlobalTheory.Mem.Col2.QChi
end


