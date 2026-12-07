-- Prove2me | Definitions.hex_d4.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaHaarMeasureDecomposition
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaHaarMeasureDecomposition
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:18:30.439524+00:00
-- url     : https://prove2.me/theorems/d401e421-6128-5766-8272-4a6a391d1aaf
-- title:
--   Iwasawa Haar Measure Decomposition
-- statement:
--   Definitions and structural lemmas for Iwasawa Haar Measure Decomposition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwasawaHaarMeasureDecomposition.lean

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_60.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Th
import Definitions.hex_30.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaDecompositionGlTwoHolds
import Definitions.hex_ea.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TestVectorNonvanishingLocal
import Theorems.hex_be.hex_20.Thm_GlobalTheory_CompanionTheory_LocalTestVectors_secondCountable_GL2
import Theorems.hex_ab.hex_04.Thm_GroundTheory_Automorphic_GLnLocal_isCompact_integralGL
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.DampedZetaMajorant
open scoped ValuativeRel
noncomputable section
namespace GlobalTheory.CompanionTheory.IwaHaar
section Abstract
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
end Abstract
section Loc
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
omit [MeasurableSpace F] [BorelSpace F] in
theorem secondCountable_units : SecondCountableTopology Fˣ :=
  isOpenEmbedding_units_val.isEmbedding.secondCountableTopology
attribute [local instance] secondCountable_units GlobalTheory.CompanionTheory.LocalTestVectors.secondCountable_GL2
def wE (p : Fˣ × Fˣ × GL (Fin 2) F) : ENNReal := ENNReal.ofReal (wR p)
def Hf (ψ : AddChar F Circle) (f : GL (Fin 2) F → ENNReal) (p : Fˣ × Fˣ × GL (Fin 2) F) : ENNReal :=
  ∫⁻ x, wE p * f (uni2 x * hI p) ∂selfDualMeasure ψ
def iwM (ψ : AddChar F Circle) : Measure (GL (Fin 2) F) :=
  Measure.map (fun q : (Fˣ × Fˣ × GL (Fin 2) F) × F => uni2 q.2 * hI q.1)
    (((mIw ψ).withDensity wE).prod (selfDualMeasure ψ))
theorem finite_restrict (ψ : AddChar F Circle) : IsFiniteMeasure ((LFS.hG ψ).restrict (K2 F)) := by
  haveI : (LFS.hG ψ).IsHaarMeasure := by unfold LFS.hG; infer_instance
  exact ⟨by rw [Measure.restrict_apply_univ]; exact (GLnLocal.isCompact_integralGL F 2).measure_lt_top⟩
attribute [local instance] finite_restrict
instance (ψ : AddChar F Circle) : SFinite (mIw ψ) := by unfold mIw; infer_instance
instance (ψ : AddChar F Circle) : SFinite (iwM ψ) := by unfold iwM; infer_instance
theorem haar_inst (ψ : AddChar F Circle) : (LFS.hG ψ).IsHaarMeasure := by
  unfold LFS.hG; infer_instance
attribute [local instance] haar_inst
theorem right_inst (ψ : AddChar F Circle) : (LFS.hG ψ).IsMulRightInvariant :=
  Measures.isMulRightInvariant_GL F 2 _
attribute [local instance] right_inst
end Loc
end GlobalTheory.CompanionTheory.IwaHaar


