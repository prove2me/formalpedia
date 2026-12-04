-- Prove2me | Definitions.hex_75.hex_bb.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieB
-- name    : Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieB
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T16:33:31.99684+00:00
-- url     : https://prove2.me/theorems/75bb9678-d1aa-5485-a36e-7b85ed743905
-- title:
--   RLLie B
-- statement:
--   Definitions and structural lemmas for RLLie B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/RLLieB.lean

import Mathlib
import Definitions.hex_e8.hex_da.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GroupGeneratedByExp
import Definitions.hex_41.hex_66.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieA
import Definitions.hex_17.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_EvIHalfTrace
import Definitions.hex_00.hex_82.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLines
import Theorems.hex_e8.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx3_top
import Theorems.hex_82.hex_00.Thm_Formalism_FourierDecayAlt_P_Mx4_top
import Theorems.hex_61.hex_96.Thm_Formalism_FourierDecayAlt_P_Mx6_WB_quad

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex SchwartzMap Matrix Filter Topology Asymptotics
open scoped Real RealInnerProductSpace ContDiff
namespace PositivityTheory.RL.Up
open GlobalTheory.RealWeil
variable {l : Type} [Fintype l]
def rhoS (w : l ⊕ l → ℝ) : Sch l →L[ℂ] Sch l := smulLeftCLM ℂ (phase w) ∘L compSubConstCLM ℂ (-pPart w)
variable [DecidableEq l]
variable (l) in

structure Meta : Type 1 where
  G : Type
  [grp : Group G]
  [top : TopologicalSpace G]
  pr : G →* Matrix.symplecticGroup l ℝ
  om : G →* (Sch l →L[ℂ] Sch l)
  quot : IsQuotientMap pr
  sgn : ∀ g, pr g = 1 → om g = 1 ∨ om g = -1
  cont : ∀ f, Continuous fun g => (om g f).toLp 2 volume
  bdd : ∀ g, ∃ L : L2 l →L[ℂ] L2 l, ∀ f, (om g f).toLp 2 volume = L (f.toLp 2 volume)
  cov : ∀ g w f, om g (rhoS w f) = rhoS ((pr g : Matrix (l ⊕ l) (l ⊕ l) ℝ) *ᵥ w) (om g f)
  line : ∀ X ∈ LieAlgebra.Symplectic.sp l ℝ, ∃ γ : ℝ → G, Continuous γ ∧ γ 0 = 1 ∧ (∀ s t, γ (s + t) = γ s * γ t) ∧
    (∀ t, (pr (γ t) : Matrix (l ⊕ l) (l ⊕ l) ℝ) = NormedSpace.exp (t • X)) ∧
    ∀ f : Sch l, HasDerivAt (fun t => (om (γ t) f).toLp 2 volume) ((quad X f).toLp 2 volume) 0
attribute [instance] Meta.grp Meta.top
end PositivityTheory.RL.Up
end


