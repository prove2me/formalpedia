-- Prove2me | Definitions.hex_b1.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LaplacianMonicAnnihilatorMeasure
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LaplacianMonicAnnihilatorMeasure
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T23:24:28.047322+00:00
-- url     : https://prove2.me/theorems/b1c88587-3e0e-53d4-b484-4ee86ca2a4a5
-- title:
--   Laplacian Monic Annihilator Measure
-- statement:
--   Definitions and structural lemmas for Laplacian Monic Annihilator Measure, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LaplacianMonicAnnihilatorMeasure.lean

import Mathlib
import Definitions.hex_29.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspRapidDecaySiegelGL_ef5aadc944433f57
import Definitions.hex_6c.hex_a0.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsHeight
import Definitions.hex_a0.hex_0f.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_DecayUniform
import Definitions.hex_a7.hex_c8.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStable
import Definitions.hex_16.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmMemArchSmooth
import Definitions.hex_9a.hex_34.Def_Development_AutomorphicSpectrum_Proofs_HermitianForms_CasOfCapelliVec
import Definitions.hex_76.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OmegaOpCommLiB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open NumberField GlobalTheory.CuspRep GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
open scoped NumberField.AdeleRing
noncomputable section
namespace GlobalTheory.CompanionTheory.HCRep.ConvLap
open Set Filter Topology MeasureTheory
section General
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} {h : IsExpLieAlgebra G 𝔤}
open IsExpLieAlgebra
end General
section Adelic
open AutomorphicForm
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
end Adelic
end GlobalTheory.CompanionTheory.HCRep.ConvLap


