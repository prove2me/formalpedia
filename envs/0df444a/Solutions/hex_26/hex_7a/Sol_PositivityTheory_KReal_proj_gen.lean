-- Prove2me | solution 1 for PositivityTheory.KReal.proj_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T03:48:22.163056+00:00
-- url     : https://prove2.me/submissions/232a6322-634a-40b2-ab9a-674b09b96eba

import Definitions.hex_f2.hex_32.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreLie
import Definitions.hex_5d.hex_26.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreProj
import Theorems.hex_ef.hex_01.Thm_PositivityTheory_KReal_graded_orth
import Theorems.hex_30.hex_f6.Thm_PositivityTheory_KReal_gen_graded

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ThetaSummability.Real ReciprocityTheory.ChartRestriction.G.ThK.Real FockH1Action MvPolynomial Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.KReal
namespace PositivityTheory.KReal
theorem _root_.solution {p q r : ℕ} (x : FV p q r 0) (dx : ℕ) (hx : (x : Pol p q r 0) ∈ homog (Ix p q × Ix r 0) dx) :
    genG (fvAct1 p q r 0) (Submodule.span ℂ {x}) ⊔ (genG (fvAct1 p q r 0) (Submodule.span ℂ {x}))ᗮ = ⊤ := by
  rw [eq_top_iff]
  intro u _
  obtain ⟨y, hy, h⟩ := graded_orth (σ := Ix p q × Ix r 0) _ (gen_graded (p := p) (q := q) (r := r) x dx hx) u
  let y' : FV p q r 0 := y
  have h1 : y' ∈ genG (fvAct1 p q r 0) (Submodule.span ℂ {x}) := hy
  have h2 : u - y' ∈ (genG (fvAct1 p q r 0) (Submodule.span ℂ {x}))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro z hz
    exact h z hz
  have := Submodule.add_mem_sup h1 h2
  rwa [add_sub_cancel] at this
end PositivityTheory.KReal
