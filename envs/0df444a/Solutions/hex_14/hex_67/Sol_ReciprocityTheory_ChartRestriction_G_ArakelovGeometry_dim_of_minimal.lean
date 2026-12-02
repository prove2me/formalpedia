-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.dim_of_minimal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T12:38:13.207427+00:00
-- url     : https://prove2.me/submissions/d430b388-3b2e-4f59-b283-40411b24ae41

import Definitions.hex_10.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_IsMultiHomogX
import Definitions.hex_75.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_DimOfMinimal
import Theorems.hex_98.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_Geo_dim_quot_minimal_add_one
import Theorems.hex_69.hex_06.Thm_P2M_RH_ReciprocityTheory_ChartRestriction_G_Geo_withBot_eq_of_add_one_58e311162724b416


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
theorem _root_.solution {W : Ideal (MRing ι)} [W.IsPrime] {s : MRing ι} (hsW : s ∉ W)
    {W' : Ideal (MRing ι)} (hW' : W' ∈ (W ⊔ Ideal.span {s}).minimalPrimes) {m : ℕ}
    (hd : ringKrullDim (MRing ι ⧸ W) = ((m + 1 + Fintype.card K : ℕ) : WithBot ℕ∞)) :
    ringKrullDim (MRing ι ⧸ W') = ((m + Fintype.card K : ℕ) : WithBot ℕ∞) := by
  have h1 := dim_quot_minimal_add_one W W' s hsW hW'
  rw [hd, show m + 1 + Fintype.card K = (m + Fintype.card K) + 1 by omega] at h1
  exact withBot_eq_of_add_one h1
end ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
