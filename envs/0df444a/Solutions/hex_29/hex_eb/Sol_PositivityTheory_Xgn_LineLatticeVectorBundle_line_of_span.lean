-- Prove2me | solution 1 for PositivityTheory.Xgn.LineLatticeVectorBundle.line_of_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T23:43:42.442895+00:00
-- url     : https://prove2.me/submissions/70b0174f-ddab-40bf-bdf4-2badc42a1573

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_4b.hex_f0.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_LineLatticeVectorBundle
import Theorems.hex_6f.hex_69.Thm_PositivityTheory_Xgn_LineLatticeVectorBundle_alt_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.LineLatticeVectorBundle
namespace PositivityTheory.Xgn.LineLatticeVectorBundle
theorem _root_.solution {Ω E N : Type} [Field Ω] [AddCommGroup E] [Module Ω E] [AddCommGroup N] [Module Ω N] {p : ℕ}
    (f : E [⋀^Fin p]→ₗ[Ω] N) (v v' : Fin p → E)
    (h : Submodule.span Ω (Set.range v') = Submodule.span Ω (Set.range v)) : ∃ c : Ω, f v' = c • f v := by
  have : ∀ i, ∃ c : Fin p → Ω, ∑ j, c j • v j = v' i := fun i =>
    (Submodule.mem_span_range_iff_exists_fun Ω).1 (h ▸ Submodule.subset_span ⟨i, rfl⟩)
  choose c hc using this
  refine ⟨(Matrix.of c).det, ?_⟩
  rw [← alt_det]
  congr 1
  funext i
  exact (hc i).symm
end PositivityTheory.Xgn.LineLatticeVectorBundle
