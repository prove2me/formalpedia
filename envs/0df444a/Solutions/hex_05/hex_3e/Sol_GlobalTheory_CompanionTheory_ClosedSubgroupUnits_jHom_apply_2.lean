-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.ClosedSubgroupUnits.jHom_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:42:30.680136+00:00
-- url     : https://prove2.me/submissions/f25d67ce-a3b8-49e4-9a29-da3b8c4f7742

import Mathlib
import Definitions.hex_cc.hex_a9.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsClosedEmbeddingOfLocallyCompact
import Definitions.hex_47.hex_d4.Def_GroundTheory_AutomorphicForms_DixmierMalliavin
import Definitions.hex_26.hex_af.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_ExpHaar
import Definitions.hex_97.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSmoothLogMemLieAlg
import Definitions.hex_8f.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsClosedMatrixGroupImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open scoped Manifold ContDiff Topology
open MeasureTheory Set GroundTheory.Automorphic
open scoped Matrix.Norms.L2Operator
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ClosedSubgroupUnits
open Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {m : ℕ}
theorem solution (e : n ⊕ n ≃ Fin m) (u : (Matrix n n ℂ)ˣ) :
    jHom e u = blk e ((u : Matrix n n ℂ), (((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ))ᵀ) := by 
  rfl
