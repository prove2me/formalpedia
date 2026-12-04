-- Prove2me | Definitions.hex_2a.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RightInvariantOfFiniteCovolume
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_RightInvariantOfFiniteCovolume
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T02:23:19.106481+00:00
-- url     : https://prove2.me/theorems/2a8e023d-4d10-537a-bedc-335b2cf30536
-- title:
--   Right Invariant Of Finite Covolume
-- statement:
--   Definitions and structural lemmas for Right Invariant Of Finite Covolume, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RightInvariantOfFiniteCovolume.lean

import Mathlib
import Definitions.hex_66.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ReLatSelf
import Definitions.hex_5a.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_VolumePerpendicular
import Definitions.hex_65.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_AdelicUnitaryGroups
import Definitions.hex_6e.hex_d9.Def_Formalism_LocalToGlobal_BesselHermitianTheta_IsAutFunDef
import Definitions.hex_15.hex_77.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_Statement
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdelicLinearIndependent
import Definitions.hex_6f.hex_56.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsGlIsometryCompEqOfNondegenerate
import Definitions.hex_a7.hex_15.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemAdelicLatticeIffLocalSelfDualCompletion
import Definitions.hex_d7.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLocalConjugationSelfDualLatticesHostStatement
import Definitions.hex_90.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAdelicUnitaryOfLocalFamilyAlmostAllTrivialStatement
import Definitions.hex_cc.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsVolumeTransportOfLatticeIsometryStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.VolumeRatioTypings
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta
open GlobalTheory.IndefiniteRowSideFullHecke.VolumePerpendicular
open GlobalTheory.VolRatioCompare (reLat)
open scoped TensorProduct Matrix ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
def OneVector (D : D7) (W : HSp D) (P Q : ℕ) (β : D.host.E) (P' Q' : ℕ) : Prop :=
  ∃ x : W.V, W.hT x x = β ∧ ∃ (W' : HSp D) (ι : W'.V →ₗ[D.host.E] W.V),
    HSpace.IsIsomEmb W' W ι ∧ LinearMap.range ι = LinearMap.ker (W.hT x) ∧ W'.SigOK ∧ (∀ τ, W'.sig τ = (P', Q')) ∧
    ∀ (μ : Measure (GA D W)) (𝓕 : Set (GA D W)) (μ' : Measure (GA D W')) (𝓕' : Set (GA D W')),
      IsVolMeas D W P Q μ → IsFundamentalDomain (GQ W) 𝓕 μ → IsVolMeas D W' P' Q' μ' →
      IsFundamentalDomain (GQ W') 𝓕' μ' →
      (μ 𝓕).toReal / (μ' 𝓕').toReal = Formalism.HermitianLatticesTheory.massRatioRightSide D.host.E W.rank
end GlobalTheory.VolumeRatioTypings


