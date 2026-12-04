-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Link1F_of_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:39:51.338651+00:00
-- url     : https://prove2.me/submissions/a71ea1cb-ddd4-427a-bdab-f28877c8bb75

import Definitions.hex_32.hex_b7.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsShort
import Definitions.hex_32.hex_2c.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_CTEqConjTranspose
import Theorems.hex_1d.hex_71.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_msCount_of_frames
import Theorems.hex_7a.hex_e8.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Link1F_of_count


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Matrix
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution
    (h : ∀ (eps : ℝ) (Fm : Formalism.MainNotions.FamP eps), (∀ (x : ℝ) (i : Fm.Ix x), Formalism.L2.Herm.FullTied (Fm.D x i)) →
      Transference → ∃ C₀ : ℝ, 3 ≤ C₀ ∧ Formalism.MainNotions.flipTwoThree.fam0 Fm fun D => ∀ u : D.what₂.Word,
        (∀ i ≤ D.R.m, FrameCoordAt D u C₀ (D.sp.X i) (Tu D u ^ (2 * D.R.f)) (D.R.N i)) ∧
        FrameCoordAt D u C₀ D.sp.X' 1 (D.R.N D.R.m - 1)) : Link1F :=
  Link1F_of_count fun eps Fm hH hT => by
    obtain ⟨C₀, hC, x0, h0⟩ := h eps Fm hH hT
    exact ⟨C₀, by linarith, x0, fun x hx hx1 i => msCount_of_frames _ C₀ hC (h0 x hx hx1 i)⟩
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
