-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ClassEpstein_witness_bbcf4a9578e1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:04:53.677752+00:00
-- url     : https://prove2.me/submissions/e3fdd928-66b7-4444-8397-d81b4f74d6bd

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_60.hex_4b.Def_GroundTheory_GlobalFields_ComplexMultiplication_AlgebraicityGalois
import Definitions.hex_1d.hex_30.Def_GroundTheory_GlobalFields_ComplexMultiplication_AlgebraicityDescent
import Definitions.hex_50.hex_dd.Def_GroundTheory_GlobalFields_ComplexMultiplication_JInvariantSurjective
import Definitions.hex_76.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_StatementsWitness

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open NumberField GroundTheory.Global GroundTheory.Global.Elliptic GroundTheory.Arith.Abelian Module IntermediateField
open scoped nonZeroDivisors Real UpperHalfPlane
noncomputable section
namespace GroundTheory.Heights₂.Heights.ChowlaSelberg
namespace ClassEpstein
theorem _root_.solution :
    ∃ (_ : PrimeDiscriminant cyclo3) (_ : cyclo3 →+* ℂ) (C : ClassGroup (𝓞 cyclo3))
      (𝔟 : (FractionalIdeal (𝓞 cyclo3)⁰ cyclo3)ˣ) (s : ℝ), ClassGroup.mk cyclo3 𝔟 = C ∧ 1 < s :=
  ⟨primeDiscriminantCyclo3, cyclo3Embedding, _, 1, 2, rfl, one_lt_two⟩
end ClassEpstein
end GroundTheory.Heights₂.Heights.ChowlaSelberg
