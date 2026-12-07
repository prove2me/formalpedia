-- Prove2me | solution 2 for GlobalTheory.ZH.MinorBundle.mem_span_OA
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:07:24.268506+00:00
-- url     : https://prove2.me/submissions/4ef4ecc2-e74c-4653-a089-3ef63adac116

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_eb.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SpanEqSpanMinor
import Definitions.hex_72.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAdaptedBasisTestLattice
import Definitions.hex_fa.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBundleOfDividingMaximalMinor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open Matrix GlobalTheory.ZH.DualLattice
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.MinorBundle
variable {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [DecidableEq J]
omit [DecidableEq J]
theorem solution (B : Matrix J J (PadicAlgCl p)) (v : J → PadicAlgCl p) :
    v ∈ Submodule.span (OA p) (Set.range B) ↔ v ∈ Submodule.span (OO p) (Set.range B) := by 
  exact Iff.rfl
