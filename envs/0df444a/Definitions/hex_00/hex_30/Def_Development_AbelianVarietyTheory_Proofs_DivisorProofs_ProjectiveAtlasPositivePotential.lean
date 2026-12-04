-- Prove2me | Definitions.hex_00.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveAtlasPositivePotential
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveAtlasPositivePotential
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T08:37:00.72448+00:00
-- url     : https://prove2.me/theorems/003039de-74dc-5b8d-b880-701377926f6f
-- title:
--   Projective Atlas Positive Potential
-- statement:
--   Definitions and structural lemmas for Projective Atlas Positive Potential, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveAtlasPositivePotential.lean

import Mathlib
import Definitions.hex_a9.hex_09.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BoundaryPolynomialFunctions
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_8b.hex_a1.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCutA
import Definitions.hex_ce.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PositivePotentialMinusSmallMultiplePsh
import Definitions.hex_5a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormLogNormPositiveStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.FubiniStudyPot
open Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions
open scoped ContDiff LinearAlgebra.Projectivization
noncomputable section
variable {n : ℕ} {Y : Type} [TopologicalSpace Y]
def fsPot {N : ℕ} (W : Y → Set Y) (hWo : ∀ x, IsOpen (W x)) (hxW : ∀ x, x ∈ W x)
    (G : Y → Y → Fin N → ℂ) : LocPot Y where
  U := W
  isOpen_U := hWo
  mem_U := hxW
  φ x y := (1 / 2 : ℝ) * Real.log (∑ i, ‖G x y i‖ ^ 2)
end
end GlobalTheory.FubiniStudyPot


