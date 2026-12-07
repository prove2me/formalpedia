-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LTPer.Tilt.near_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:58:36.16249+00:00
-- url     : https://prove2.me/submissions/d2a5c610-4265-4e52-af80-a985d4ea1fe2

import Mathlib
import Definitions.hex_ce.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMod
import Definitions.hex_cd.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationLtOneOfEq
import Definitions.hex_46.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalEmbeddingRangeEqField
import Definitions.hex_c8.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniformizerGaloisAction
import Definitions.hex_92.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormSubLeOfNear
import Theorems.hex_31.hex_e2.Thm_GlobalTheory_CompanionTheory_LTPer_Tilt_norm_sh_add_sub_le
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.CompanionTheory.LTHodge GlobalTheory.CompanionTheory.LTPer
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LTPer GlobalTheory.CompanionTheory.LTPer.Tilt
variable {l : ℕ} [Fact l.Prime]
variable {ρ : ℝ}
namespace GlobalTheory.CompanionTheory.LTPer.Tilt
theorem _root_.solution (hρ : ‖(l : ℂ_[l])‖ ≤ ρ) {x y : Tl l} {A B : ℂ_[l]} (hx : ‖sh x - A‖ ≤ ρ)
    (hy : ‖sh y - B‖ ≤ ρ) : ‖sh (x + y) - (A + B)‖ ≤ ρ := by
  have e : sh (x + y) - (A + B) = (sh (x + y) - (sh x + sh y)) + ((sh x - A) + (sh y - B)) := by ring
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((norm_sh_add_sub_le x y).trans hρ)
    ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)))
end GlobalTheory.CompanionTheory.LTPer.Tilt
