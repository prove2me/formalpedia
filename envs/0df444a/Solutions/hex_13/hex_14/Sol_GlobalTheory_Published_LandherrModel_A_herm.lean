-- Prove2me | solution 1 for GlobalTheory.Published.LandherrModel.A_herm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:11:29.551056+00:00
-- url     : https://prove2.me/submissions/b6472493-44a8-4473-bd3e-6de0a05fce1b

import Mathlib
import Definitions.hex_45.hex_86.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AdelicLattices__AlgebraMapNormOfBasisOneSqrt_07cf76d090f2548e
import Definitions.hex_46.hex_3d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AdelicLattices__ThreeNeSqAddSq_1d50bb000ba911cd
import Theorems.hex_1f.hex_37.Thm_GlobalTheory_Published_LandherrModel_cc_ii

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
theorem _root_.solution (a b : Fin 2) : cc (A a b) = A b a := by
  have h3 : IsCMField.complexConj Qi 3 = 3 := map_ofNat _ 3
  fin_cases a <;> fin_cases b <;> simp [A, cc, cc_ii, h3]
end GlobalTheory.Published.LandherrModel
