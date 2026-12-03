-- Prove2me | solution 1 for GlobalTheory.exists_form_degree_le_hilbertDegree_eval_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:28:25.060601+00:00
-- url     : https://prove2.me/submissions/1174b34a-705d-4334-ad8c-bc97a02f3c09

import Mathlib
import Definitions.hex_1f.hex_82.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MonomialCountAndBinomialEstimates
import Definitions.hex_cd.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_XSmulMemWeightedHomogeneousSubmodule
import Definitions.hex_ee.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LeadingCoeffNonnegOfEventuallyEvalNat
import Definitions.hex_56.hex_06.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_Integral
import Definitions.hex_d2.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_IntegralStatementPfA
import Definitions.hex_b8.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFormDegreeLeHilbertDegreeEvalNeZero
import Theorems.hex_8b.hex_05.Thm_GlobalTheory_exists_form_degree_le_of_isHilbertPoly
import Theorems.hex_5d.hex_cb.Thm_GlobalTheory_cast_hilbertDegree
import Theorems.hex_73.hex_33.Thm_GlobalTheory_isHilbertPoly_idealHilbertPoly


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Module
open GlobalTheory
open MvPolynomial ProjCut ReciprocityTheory.ChartRestriction.G.AR.Up.IntPf
attribute [local instance] MvPolynomial.gradedAlgebra
variable {ι k : Type*} [Field k]
namespace GlobalTheory
theorem _root_.solution [Infinite k] [Finite ι]
    {P : Ideal (MvPolynomial ι k)} [P.IsPrime]
    (hPh : P.IsHomogeneous (homogeneousSubmodule ι k)) (hne : ∃ i, X i ∉ P)
    (y : ι → k) (hy : ∃ f ∈ P, eval y f ≠ 0) :
    ∃ d ≤ hilbertDegree P, ∃ f ∈ P, f.IsHomogeneous d ∧ eval y f ≠ 0 := by
  obtain ⟨d, f, hf, hfd, hd, hy⟩ := exists_form_degree_le_of_isHilbertPoly hPh hne
    (isHilbertPoly_idealHilbertPoly hPh) y hy
  rw [← cast_hilbertDegree hPh] at hd
  exact ⟨d, by exact_mod_cast hd, f, hf, hfd, hy⟩
end GlobalTheory
