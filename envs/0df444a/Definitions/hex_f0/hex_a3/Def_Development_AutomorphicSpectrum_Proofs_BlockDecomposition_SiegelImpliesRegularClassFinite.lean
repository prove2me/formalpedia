-- Prove2me | Definitions.hex_f0.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelImpliesRegularClassFinite
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelImpliesRegularClassFinite
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T10:35:48.182732+00:00
-- url     : https://prove2.me/theorems/f0a3a68d-77c7-53e7-b6be-e28f0860c6f1
-- title:
--   Siegel Implies Regular Class Finite
-- statement:
--   Definitions and structural lemmas for Siegel Implies Regular Class Finite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SiegelImpliesRegularClassFinite.lean

import Mathlib
import Definitions.hex_d8.hex_d9.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_RegularClassTraces_RegClassFin
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_47.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointRadical
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_b6.hex_0a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ParabolicLeviDecomposition
import Definitions.hex_67.hex_6d.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_IwahoriSubgroup
import Definitions.hex_3e.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StabUpTo
import Definitions.hex_3b.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelCompactTranslateBoundStatement
import Definitions.hex_90.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RegularSemisimpleFlagStabilizerStatement
import Definitions.hex_91.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsWittComplementFrameStatement
import Definitions.hex_03.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameStabilizerFlagCriterionStatement
import Definitions.hex_6b.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameStabilizerFlagConverseStatement
import Definitions.hex_df.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DeepConeWeightRatioBoundStatement
import Definitions.hex_24.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactArchimedeanEntriesBoundedStatement
import Definitions.hex_a6.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusArchimedeanFrameConjugationStatement
import Definitions.hex_93.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MinimalParabolicArchimedeanStabilizesStatement
import Definitions.hex_78.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanMatrixPreservesFormStatement
import Definitions.hex_c8.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanRationalEmbeddingMapStatement
import Definitions.hex_44.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactFiniteRationalDenominatorStatement
import Definitions.hex_45.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoundedIntegralMatricesFiniteStatement
import Definitions.hex_f9.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RationalPointsEqEmbeddingStatement
import Definitions.hex_69.hex_73.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsSideFurther
import Theorems.hex_3f.hex_a8.Thm_GlobalTheory_UpqTopology_left_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet
open Formalism.UG (cT)
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ENNReal
noncomputable section
namespace GlobalTheory.CompanionTheory.CFin
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def swapIdx (r m : ℕ) : Idx r m ≃ Idx r m where
  toFun u := match u with
    | .inl i => .inr (.inr i)
    | .inr (.inl k) => .inr (.inl k)
    | .inr (.inr i) => .inl i
  invFun u := match u with
    | .inl i => .inr (.inr i)
    | .inr (.inl k) => .inr (.inl k)
    | .inr (.inr i) => .inl i
  left_inv u := by rcases u with i | k | i <;> rfl
  right_inv u := by rcases u with i | k | i <;> rfl
section Levi
variable {σ : E →ₐ[F] E} {n r m : ℕ} {J : Matrix (Fin n) (Fin n) E} {X Y : Matrix (Fin n) (Fin r) E}
  {Z : Matrix (Fin n) (Fin m) E} {Qi : Matrix (Idx r m) (Fin n) E}
end Levi
section Arch
variable {σ : E →ₐ[F] E} {n r m : ℕ} {J : Matrix (Fin n) (Fin n) E} {X Y : Matrix (Fin n) (Fin r) E}
  {Z : Matrix (Fin n) (Fin m) E} {Qi : Matrix (Idx r m) (Fin n) E}
end Arch
section Classes
variable {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
end Classes
end GlobalTheory.CompanionTheory.CFin
end


