-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_MuLineNormEq_valAt_torusSmul_da3827081cb0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:47:01.620859+00:00
-- url     : https://prove2.me/submissions/eb00ed22-a881-4389-aa6f-43dd7826bfc9

import Mathlib
import Definitions.hex_4c.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_MuLineNormEq
import Definitions.hex_10.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_MuFrameNormIndep
import Definitions.hex_a9.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_EventuallyInFrameDomain
import Definitions.hex_c2.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_GramMatrices_PGramAtPosDef
import Definitions.hex_a7.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PMuLineNormEq
import Theorems.hex_92.hex_69.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_IsValueAt_smul_91122206a473
import Theorems.hex_53.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_valAt_eq_ef931fa7190d
import Theorems.hex_96.hex_14.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_isValueAt_iff_ed4af8d9ca80
import Theorems.hex_3f.hex_44.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_valAt_eq_31bc992f98c6


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix ComplexOrder
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)]
open GroundTheory.Heights₂.Heights.NineStatements.MuLineNormEq
omit [Algebra ℚ Ω]
namespace GroundTheory.Heights₂.Heights.NineStatements.MuLineNormEq
theorem _root_.solution {y : (Σ k, ι k) → Ω} {w : (Σ k, ι k) → ℂ} (hw : w ∈ mcPts (mCoordIdeal y))
    {s : K → ℂ} (hs : ∀ k, s k ≠ 0) (hsw : torusSmul s w ∈ mcPts (mCoordIdeal y)) {a : Ω} {v : ℂ}
    (hv : IsValueAt y a w v) : valAt y a (torusSmul s w) = valAt y a w := by
  rw [LowerBoundFree.valAt_eq hw hv]
  exact LowerBoundFree.valAt_eq hsw
    (HermMetricEq.isValueAt_iff.2 ((HermMetricEq.isValueAt_iff.1 hv).smul s hs))
end GroundTheory.Heights₂.Heights.NineStatements.MuLineNormEq
