-- Prove2me | Definitions.hex_b4.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitRepresentationHypothesis
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitRepresentationHypothesis
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:29:13.947474+00:00
-- url     : https://prove2.me/theorems/b4a71224-76f3-510b-99fc-773d512919af
-- title:
--   Split Representation Hypothesis
-- statement:
--   Definitions and structural lemmas for Split Representation Hypothesis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitRepresentationHypothesis.lean

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_d0.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableCharMul
import Definitions.hex_62.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormUnitPair
import Theorems.hex_8b.hex_27.Thm_GlobalTheory_CompanionTheory_SplitGauss_trace_swap
import Theorems.hex_2f.hex_61.Thm_GlobalTheory_CompanionTheory_WeilSplit_norm_pair
import Theorems.hex_d2.hex_25.Thm_GlobalTheory_CompanionTheory_WeilSplit_nsg_pair

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
noncomputable section
namespace GlobalTheory.CompanionTheory.SplitRep
open GlobalTheory.CompanionTheory.WeilSplit (norm_pair nsg_pair)
open GlobalTheory.CompanionTheory.SplitGauss (trace_swap)
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
def scaleH [IsTopologicalRing F] {s : F} (hs : s ≠ 0) : (F × F) ≃ₜ (F × F) :=
  (Homeomorph.mulLeft₀ s hs).prodCongr (Homeomorph.mulLeft₀ s hs)
def Good (χ : AddChar F Circle) (h : Matrix (Fin 2) (Fin 2) F) : Prop :=
  h.det = 1 ∧ ∀ g : Matrix (Fin 2) (Fin 2) F, g.det = 1 → ∀ Φ ∈ SBE (F × F),
    rWS χ h Φ ∈ SBE (F × F) ∧ rWS χ (g * h) Φ = rWS χ g (rWS χ h Φ)
end GlobalTheory.CompanionTheory.SplitRep


