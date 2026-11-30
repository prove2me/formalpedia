-- Prove2me | solution 1 for GlobalTheory.ZH.MinorBundle.mem_span_OA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:43:47.654962+00:00
-- url     : https://prove2.me/submissions/3d6a43f6-2150-4bd5-ab9c-205843fb2b95

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_eb.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SpanEqSpanMinor
import Definitions.hex_72.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAdaptedBasisTestLattice
import Definitions.hex_fa.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBundleOfDividingMaximalMinor
import Theorems.hex_e2.hex_a9.Thm_GlobalTheory_ZH_MinorBundle_mem_OA
import Theorems.hex_6c.hex_f7.Thm_GlobalTheory_ZH_MinorBundle_mem_span_OO
import Theorems.hex_b8.hex_72.Thm_GlobalTheory_ZH_DualLattice_mem_span_rows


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
namespace GlobalTheory.ZH.MinorBundle
theorem _root_.solution (B : Matrix J J (PadicAlgCl p)) (v : J → PadicAlgCl p) :
    v ∈ Submodule.span (OA p) (Set.range B) ↔ v ∈ Submodule.span (OO p) (Set.range B) := by
  simp only [mem_span_OO, mem_span_rows, mem_OA]
end GlobalTheory.ZH.MinorBundle
