-- Prove2me | solution 1 for GlobalTheory.FlagPoly.rename_perm_invForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T20:46:46.700082+00:00
-- url     : https://prove2.me/submissions/03f789dc-8506-40ec-8ab9-e0a275b57d96

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_1a.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqualCoeffsOfSymmetric

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory GlobalTheory.FlagPoly
namespace GlobalTheory.FlagPoly
theorem _root_.solution {ι : Type} [Fintype ι] (N j : ℕ) (σ : ι ≃ ι) (al be : ι → ℝ) :
    rename (fun x : ι × Fin N => (σ x.1, x.2)) (invForm (N := N) j al be)
      = invForm j (fun τ => al (σ.symm τ)) (fun τ => be (σ.symm τ)) := by
  unfold invForm
  rw [map_sum]
  conv_rhs => rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp [pLow, pHigh, map_sum]
end GlobalTheory.FlagPoly
