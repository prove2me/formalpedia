-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.eq_xiExp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:34:02.226149+00:00
-- url     : https://prove2.me/submissions/9e92d3d8-94f3-4b5d-9e69-dcd71772e094

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_8b.hex_11.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegLow
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_e6.hex_5b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_BlockRank
import Theorems.hex_ee.hex_3c.Thm_Formalism_MainNotions_ColumnSystems_Pf_xiExp_xi
import Theorems.hex_27.hex_da.Thm_Formalism_MainNotions_ColumnSystems_Pf_xiExp_other

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {N r : ℕ} [NeZero r] (D : BlockData N)
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (N r t : ℕ) (μ : BVar N r t →₀ ℕ) (h : ∀ v ∈ μ.support, ∃ c, v = xiVar N r t c) :
    μ = xiExp N r t fun c => μ (xiVar N r t c) := by
  ext v
  by_cases hv : ∃ c, v = xiVar N r t c
  · obtain ⟨c, rfl⟩ := hv
    rw [xiExp_xi]
  · rw [xiExp_other _ _ _ _ _ (fun c hc => hv ⟨c, hc⟩)]
    by_contra h0
    exact hv (h v (Finsupp.mem_support_iff.2 h0))
end Formalism.MainNotions.ColumnSystems.Pf
