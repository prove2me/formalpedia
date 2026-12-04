-- Prove2me | Definitions.hex_46.hex_c2.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_SiegelGrowthForms_IsGrowFormEvAt
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_SiegelGrowthForms_IsGrowFormEvAt
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T06:50:46.927813+00:00
-- url     : https://prove2.me/theorems/46c2f0f2-d4d5-5fc0-b7b4-493312536e67
-- title:
--   Is Grow Form Ev At
-- statement:
--   Definitions and structural lemmas for Is Grow Form Ev At, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/EisensteinSeriesG2/SiegelGrowthForms/IsGrowFormEvAt.lean

import Definitions.hex_cf.hex_7f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_SiegelGrowthForms_SiegelMult
import Definitions.hex_85.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinHalfHoldsStatement
import Mathlib
import Definitions.hex_3d.hex_22.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFactorisationHolomorphic
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_24.hex_fa.Thm_GlobalTheory_ThK_Dbl_An_BC_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace SiegelEisensteinSeries.BRoad
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
def OneVarFactor : Prop :=
  ∀ A : ℂ → ℂ, Differentiable ℂ A → (∃ z, A z ≠ 0) → ∀ s₀ : ℂ, ∃ (k : ℕ) (U : Set ℂ) (u : ℂ → ℂ),
    IsOpen U ∧ s₀ ∈ U ∧ DifferentiableOn ℂ u U ∧ ∀ s ∈ U, u s ≠ 0 ∧ A s = (s - s₀) ^ k * u s
def evAt {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
    {Y : Spc F E n} (x : G2 σ Y) : modFun σ Y →ₗ[ℂ] ℂ :=
  (LinearMap.proj x).comp (modFun σ Y).subtype
end SiegelEisensteinSeries.BRoad


