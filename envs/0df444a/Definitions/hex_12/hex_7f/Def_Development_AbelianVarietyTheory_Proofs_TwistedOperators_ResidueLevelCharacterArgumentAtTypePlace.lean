-- Prove2me | Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ResidueLevelCharacterArgumentAtTypePlace
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ResidueLevelCharacterArgumentAtTypePlace
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T20:17:37.628558+00:00
-- url     : https://prove2.me/theorems/127fc3dc-16e3-5d93-b729-fc496c11b3d0
-- title:
--   Residue Level Character Argument At Type Place
-- statement:
--   Definitions and structural lemmas for Residue Level Character Argument At Type Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ResidueLevelCharacterArgumentAtTypePlace.lean

import Mathlib
import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_4f.hex_9f.Def_Formalism_LocalToGlobal_IndefiniteReal_EvalTieTOne
import Definitions.hex_95.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalEmbedding
import Definitions.hex_a3.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowLevelMatch
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_66.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiagGLConjApply
import Definitions.hex_c2.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CPAsIdeal
import Definitions.hex_63.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SurjectiveReductionOntoFiniteLevelGroup
import Definitions.hex_5b.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypePlacesOverNormAndCoverWithConjugates
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_10.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_FlagLevelCharacterEqPsiDivN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField IsDedekindDomain
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SeeConjRead
noncomputable section
namespace GlobalTheory.SeeResAt
open Classical Matrix GlobalTheory.SeeConjChar
section Ring
variable {A κ : Type} [CommRing A] [CommRing κ] {S : Subring A} (π : S →+* κ)
def resOf (x : A) : κ := if hx : x ∈ S then π ⟨x, hx⟩ else 0
end Ring
def nxtPos (ρ k a : ℕ) : ℕ := if a + 1 < ρ then a + 1 else ρ + k
theorem nxtPos_le (ρ k a : ℕ) : nxtPos ρ k a ≤ ρ + k := by
  unfold nxtPos; split_ifs <;> omega
section Core
open Formalism.L2.SG.HidaSetting PI.UnitaryDimensionFormula.unitaryCongruence
open scoped TensorProduct
end Core
end GlobalTheory.SeeResAt


