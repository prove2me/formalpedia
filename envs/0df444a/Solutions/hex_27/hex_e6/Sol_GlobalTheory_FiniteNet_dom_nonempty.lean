-- Prove2me | solution 1 for GlobalTheory.FiniteNet.dom_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T12:08:14.999983+00:00
-- url     : https://prove2.me/submissions/ab6d43c4-b0c4-4f28-ad4f-9d5dede3a24d

import Mathlib
import Definitions.hex_74.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MaxBoundPf
import Definitions.hex_c3.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_OrthonormalFlagTranslateHolds
import Definitions.hex_59.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MajLactRmul
import Definitions.hex_c5.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_NormProdSignMulDetSubmatrixSubOneLe
import Definitions.hex_df.hex_89.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThickPointHyperbolic
import Definitions.hex_af.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFinsetTypesOfBoundedBases
import Definitions.hex_ae.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFinsetMeetingFibres
import Definitions.hex_90.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FirstRaisingMemEquivariant
import Definitions.hex_26.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsNetOfThickPoints
import Theorems.hex_ea.hex_22.Thm_PIW_FdPA_orthonormal_domain


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD
open Matrix hiding gram
open scoped ComplexConjugate
open GlobalTheory
open GlobalTheory.FiniteNet
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.FiniteNet
theorem _root_.solution (X : Data E r) : X.dom.Nonempty := by
  choose p _ hp using X.signature
  exact ⟨fun τ => p τ, PIW.FdPA.orthonormal_domain r X _ hp⟩
end GlobalTheory.FiniteNet
