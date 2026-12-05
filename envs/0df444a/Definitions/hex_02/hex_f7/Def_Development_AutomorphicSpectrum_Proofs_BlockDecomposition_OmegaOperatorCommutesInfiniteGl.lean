-- Prove2me | Definitions.hex_02.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OmegaOperatorCommutesInfiniteGl
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OmegaOperatorCommutesInfiniteGl
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T23:23:08.529932+00:00
-- url     : https://prove2.me/theorems/02f7dd96-697d-5ad2-982d-9702ca72bce7
-- title:
--   Omega Operator Commutes Infinite Gl
-- statement:
--   Definitions and structural lemmas for Omega Operator Commutes Infinite Gl, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OmegaOperatorCommutesInfiniteGl.lean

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
namespace GlobalTheory.CompanionTheory.HCRep
open AutomorphicForm GlobalTheory.CompanionTheory.ArchSmooth
section General
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] {ι : Type*} [Fintype ι] [DecidableEq ι]
end General
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
end GlobalTheory.CompanionTheory.HCRep
end


