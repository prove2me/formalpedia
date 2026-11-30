-- Prove2me | solution 1 for Formalism.L2.Th1.H.Inh.thHalf_not
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:22:23.629224+00:00
-- url     : https://prove2.me/submissions/d4cc9f1e-4247-42f4-a8b8-8593cde7c474

import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_7c.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_CayleyGaussianIntegralsCongrFact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.H Formalism.L2.Th1.H.Inh
open Formalism.L2.Th1.H
open Formalism.L2.Th1.F (cmPair cmTheta)
namespace Formalism.L2.Th1.H.Inh
theorem _root_.solution : th / 2 ∉ L7.lattice := by
  have e : L7.ω₂ / 2 = th / 2 := by show (1 : ℂ) * cmTheta 1 7 / 2 = cmTheta 1 7 / 2; ring
  rw [← e]
  exact L7.ω₂_div_two_notMem_lattice
end Formalism.L2.Th1.H.Inh
