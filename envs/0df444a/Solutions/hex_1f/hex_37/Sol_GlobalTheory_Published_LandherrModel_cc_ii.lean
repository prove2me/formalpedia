-- Prove2me | solution 1 for GlobalTheory.Published.LandherrModel.cc_ii
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:03:28.876334+00:00
-- url     : https://prove2.me/submissions/f52dd169-2a7a-45ca-b212-9088fade8eaa

import Mathlib
import Definitions.hex_45.hex_86.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AdelicLattices__AlgebraMapNormOfBasisOneSqrt_07cf76d090f2548e
import Definitions.hex_46.hex_3d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AdelicLattices__ThreeNeSqAddSq_1d50bb000ba911cd
import Theorems.hex_cc.hex_74.Thm_GlobalTheory_Published_LandherrModel_ii_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Matrix TensorProduct ComplexConjugate
open ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.LandherrModel
namespace GlobalTheory.Published.LandherrModel
theorem _root_.solution : IsCMField.complexConj Qi ii = -ii := by
  let τ : Qi →+* ℂ := Classical.choice inferInstance
  apply τ.injective
  have h : τ ii * τ ii = -1 := by rw [← map_mul, ii_mul]; simp
  have h' : τ ii = Complex.I ∨ τ ii = -Complex.I := by
    rw [← mul_self_eq_mul_self_iff, h]; simp
  rw [IsCMField.complexEmbedding_complexConj, map_neg]
  rcases h' with h' | h' <;> simp [h']
end GlobalTheory.Published.LandherrModel
