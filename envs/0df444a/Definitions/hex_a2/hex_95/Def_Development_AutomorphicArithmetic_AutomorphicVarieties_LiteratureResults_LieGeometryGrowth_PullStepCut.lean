-- Prove2me | Definitions.hex_a2.hex_95.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_PullStepCut
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_PullStepCut
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-19T01:00:15.868277+00:00
-- url     : https://prove2.me/theorems/a2956544-a637-50c0-a119-805aa05e08e1
-- title:
--   Pull Step Cut
-- statement:
--   Definitions and structural lemmas for Pull Step Cut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/LieGeometryGrowth/PullStepCut.lean

import Definitions.hex_f1.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_PullStmt
import Theorems.hex_09.hex_ed.Thm_Formalism_ExtensionFiltration_HermitianIdempotentFrameLemmas_cut_mem
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.Af GlobalTheory.UnitaryBC UpperTheory.V.Lit.Geo
open scoped ContDiff Topology
section SlopeTestRemainingChoices
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
theorem cut_chart (Ψ : ℂ → ℂ) (φ : GA E a → ℂ) (g : GA E a) {x : Lie E a} (hx : x ∈ invSet E a) :
    chart (fun h => Ψ (φ h)) g x = Ψ (chart φ g x) := by
  obtain ⟨y, hy⟩ := hx
  obtain rfl : x = toL y.val := hy.symm
  rw [chart_val, chart_val]
theorem cut_mem {Ψ : ℂ → ℂ} (hΨ : ContDiff ℝ ∞ Ψ) (φ : Sm E a) : (fun h => Ψ (φ.1 h)) ∈ Sm E a := fun g =>
  (hΨ.comp_contDiffOn (φ.2 g)).congr fun _ hx => cut_chart Ψ φ.1 g hx
end SlopeTestRemainingChoices
noncomputable def cutRe (R : ℝ) (z : ℂ) : ℝ := Real.smoothTransition (R + 1 - z.re)
noncomputable def cutFn (R : ℝ) (z : ℂ) : ℂ := cutRe R z


